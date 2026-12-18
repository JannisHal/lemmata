module

public import Lemmata.PerfectComm.Paper.Run

@[expose] public section

/-! Communication semantics for the public runs in Appendix C.

A plan executes the exact earlier prefix. It can be used directly with a
continuation protocol. We also obtain ordinary deletion trees by letting
each owner delete all the vertices they certified, and restricting the
answer to the resulting subset. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Old
open Finset Classical
open StabGen (Tree Checked)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {U W V : Finset α}
  {a b c m n t e : ℕ} {w : α → ℝ} {P : Finset α → Report α → Prop}

inductive Plan (G : SimpleGraph α) (P : Finset α → Report α → Prop) :
    Finset α → ℕ → Prop where
  | done {U : Finset α} {c : ℕ} {ρ : Report α} (ok : P U ρ) : Plan G P U c
  | ask {U : Finset α} {c a b : ℕ} (L : Run α) (leg : Legal G L)
      (pos : 0 < a) (len : L.length+1 ≤ 2^a) (cost : a+a+b ≤ c)
      (steps : ∀ i, Plan G P (U \ drop L i) b) : Plan G P U c

lemma Plan.compute (h : Plan G P U c) (val : Finset α → Finset α)
    (next : ∀ Z, Z ⊆ U → ∀ ρ, P Z ρ → Computes (game G) (fun K S => val (common Z K S)) n) :
    Computes (game G) (fun K S => val (common U K S)) (c+n) := by
  induction h with
  | @done U c ρ ok => exact (next U le_rfl _ ok).pad (Nat.le_add_left ..)
  | @ask U c a b L leg _ len cost _ ih =>
    let send (f) (K : Finset α) : Fin (L.length+1) :=
      ⟨report f K L,Nat.lt_succ_of_le (report_le ..)⟩
    have size : Fintype.card (Fin (L.length+1)) ≤ 2^a := by simpa using len
    apply Computes.ask (b:=a+(b+n)) true (send true) size (by omega)
    intro i
    apply Computes.ask (b:=b+n) false (send false) size le_rfl
    intro j
    let r := fun f : Bool => if f then i.val else j.val
    apply (ih r (fun Z sub => next _ (sub.trans sdiff_subset))).mono
      (fun _ _ hp => hp.1.1) le_rfl
    rintro K S ⟨⟨hp,x⟩,y⟩
    have eq : r = reports L K S := by
      funext f
      cases f
      · exact congrArg Fin.val y.symm
      · exact congrArg Fin.val x.symm
    rw [eq]
    exact congrArg val (leg.common_eq hp U)

lemma Plan.locates (h : Plan G P U c)
    (next : ∀ Z, Z ⊆ U → ∀ ρ, P Z ρ → Locates G Z n) : Locates G U (c+n) :=
  h.compute id next

lemma Plan.checked (h : Plan G P U c)
    (closed : ∀ Z ρ, P Z ρ → ∀ Y, Y ⊆ Z → ∃ σ, P Y σ)
    (wu : W ⊆ U) : ∃ T : Tree α (Report α), Checked G W c T P := by
  induction h generalizing W with
  | done ok =>
    obtain ⟨σ,hs⟩ := closed _ _ ok W wu
    exact ⟨.done W σ,.done hs⟩
  | @ask U c a b L leg pos len cost _ ih =>
    let I := Fin (L.length+1)
    let D (f : Bool) (i : I) := own f L i.val
    have safe (f : Bool) : StabGen.Avoid G f (D f) := by
      intro K cl
      exact ⟨⟨report f K L,Nat.lt_succ_of_le (report_le ..)⟩,leg.safe cl⟩
    have branch (i j : I) :
        ∃ T : Tree α (Report α), Checked G ((W \ D true i) \ D false j) b T P := by
      let r := fun f : Bool => if f then i.val else j.val
      apply ih r
      intro x hx
      obtain ⟨hxi,xj⟩ := mem_sdiff.mp hx
      obtain ⟨xw,xi⟩ := mem_sdiff.mp hxi
      exact mem_sdiff.mpr ⟨wu xw,fun e => (mem_union.mp (drop_sub L r e)).elim xi xj⟩
    choose T ok using branch
    exact ⟨.ask true _ (D true) (fun i => .ask false _ (D false) (T i)),
      .ask pos len (b:=a+b) (by omega) (safe true)
        (fun i => .ask pos len le_rfl (safe false) (ok i))⟩

lemma closed (nn : NN w) (pw : 0 < Weighted.mass w V) {Z : Finset α} {ρ : Report α}
    (ok : Valid G w V m a t e 0 Z ρ) (Y : Finset α) (sub : Y ⊆ Z) :
    ∃ σ, Valid G w V m a t e 0 Y σ := by
  have empty : ρ.1 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ok.size)
  have old := ok.active
  rw [empty,sdiff_empty] at old
  have stage : StabGen.Stage G w V m a t e (Y \ ∅) ρ.2 := by
    rw [sdiff_empty]
    exact ⟨old.len,old.log,((damp_nn nn _ _).mono sub).trans old.total⟩
  exact ⟨_,Valid.make pw nn (sub.trans ok.subset) (empty_subset _) le_rfl stage⟩

end Lemmata.PerfectComm.Paper.Old
