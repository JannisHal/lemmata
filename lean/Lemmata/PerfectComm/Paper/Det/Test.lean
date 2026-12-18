module

public import Lemmata.PerfectComm.Paper.Det.Build

@[expose] public section

/-! An owner names the intersection with a stable set. The other player confirms or rejects the name. On a positive answer both players can exclude all remaining alternatives. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det.Final
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)
open Lemmata.PerfectComm.Multi (slots slot_total)
variable {α : Type} {G F : SimpleGraph α} {l : Logbook α} {V U T B Z : Finset α}
  {m a t e r L J u d : ℕ} {f : Bool} {ρ : Report α}

def discard (F : SimpleGraph α) (V B : Finset α) :=
  if B.Nonempty then (V \ B) \ shadow F V B else ∅

lemma avoid {K : Finset α} (cl : F.IsClique (K : Set α)) (meet : ¬Disjoint K B)
    (V : Finset α) : Disjoint K (discard F V B) := by
  obtain ⟨x,hx,xb⟩ := not_disjoint_iff.mp meet
  refine disjoint_left.mpr fun y yk hy => ?_
  rw [discard,ite_eq_left (show B.Nonempty from ⟨x,xb⟩)] at hy
  obtain ⟨hs,no⟩ := mem_sdiff.mp hy
  obtain ⟨yv,yb⟩ := mem_sdiff.mp hs
  have ne : x ≠ y := by rintro rfl; exact yb xb
  exact no (mem_shadow.mpr ⟨yv,x,xb,cl hx yk ne⟩)

lemma out {x y : α} (small : B.card ≤ 1) (xb : x ∈ B) (yv : y ∈ V)
    (ne : x ≠ y) (ok : y ∉ discard F V B) : F.Adj x y := by
  have yb : y ∉ B := fun hy => ne (card_le_one.mp small x xb y hy)
  rw [discard,ite_eq_left (show B.Nonempty from ⟨x,xb⟩)] at ok
  have ys : y ∈ shadow F V B :=
    by_contra (fun bad => ok (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yv,yb⟩,bad⟩))
  obtain ⟨z,hz,adj⟩ := (mem_shadow.mp ys).2
  rwa [card_le_one.mp small x xb z hz]

def Unique (T U : Finset α) := ∀ x ∈ U, x ∈ T → ∀ y ∈ U, x = y
lemma Unique.sub (h : Unique T V) (sub : U ⊆ V) : Unique T U :=
  fun x hx xt y hy => h x (sub hx) xt y (sub hy)

variable [StabGen.Labels α]

def test (G : SimpleGraph α) (f : Bool) (V T : Finset α) : Tree α Unit :=
  (Tree.send V f (choices T 1) (fun B => (T \ B) ∪ discard (color G f) V B)).bind fun W B =>
    (Tree.send W (!f) (univ : Finset Bool) (fun b =>
      if b then discard (color G (!f)) W B else B)).bind fun U _ => .done U ()

theorem test_ok (pl : 0 < L) (cap : T.card < 2^L)
    (st : (color G f).IsIndepSet (T : Set α)) (V : Finset α) :
    Checked G V (L+1) (test G f V T) (fun U _ => Unique T U) := by
  let D (B : Finset α) := (T \ B) ∪ discard (color G f) V B
  have first : Checked G V L (Tree.send V f (choices T 1) D)
      (fun W B => W = V \ D B ∧ B.card ≤ 1) := by
    refine Checked.send pl ((choices_size ..).trans (by simpa using cap)) ?_
      (fun _ m => ⟨rfl,(mem_choices.mp m).2⟩)
    intro K cl
    refine ⟨K ∩ T,mem_choices.mpr ⟨inter_subset_right,Hit.atMostOne cl st⟩,?_⟩
    refine disjoint_union_right.mpr ⟨disjoint_left.mpr (fun x hx m =>
      (mem_sdiff.mp m).2 (mem_inter.mpr ⟨hx,(mem_sdiff.mp m).1⟩)),?_⟩
    by_cases empty : Disjoint K T
    · rw [disjoint_iff_inter_eq_empty.mp empty]
      -- A pass imposes no extra neighborhood restriction.
      simp [discard]
    exact avoid cl (by simpa [disjoint_iff_inter_eq_empty,← inter_assoc] using empty) V
  apply first.bind
  intro W sub B data
  let E (b : Bool) := if b then discard (color G (!f)) W B else B
  have second : Checked G W 1 (Tree.send W (!f) univ E) (fun U b => U = W \ E b) := by
    refine Checked.send (by decide) (by simp) ?_ (fun _ _ => rfl)
    intro K cl
    by_cases h : Disjoint K B
    · exact ⟨false,mem_univ _,h⟩
    · exact ⟨true,mem_univ _,avoid cl h W⟩
  apply second.thenDo (n:=0) le_rfl
  intro U uw b eq
  apply Checked.done
  intro x xu xt y yu
  have kept (v : α) (hv : v ∈ U) : v ∉ D B := (mem_sdiff.mp (data.1 ▸ uw hv : v ∈ V \ D B)).2
  have xb : x ∈ B :=
    by_contra fun no => kept x xu (mem_union_left _ (mem_sdiff.mpr ⟨xt,no⟩))
  have stay (v : α) (hv : v ∈ U) : v ∉ E b :=
    (mem_sdiff.mp (eq ▸ hv : v ∈ W \ E b)).2
  cases b with
  | false => exact (stay x xu xb).elim
  | true =>
    by_contra ne
    have left := out (F:=color G f) data.2 xb (sub (uw yu)) ne
      (fun bad => kept y yu (mem_union_right _ bad))
    have right := out (F:=color G (!f)) data.2 xb (uw yu) ne (stay y yu)
    cases f <;> simp [color] at left right <;> tauto

end Lemmata.PerfectComm.Paper.Det.Final
