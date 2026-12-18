module

public import Lemmata.PerfectComm.Paper.BaseStep
public import Lemmata.PerfectComm.Paper.Cut

@[expose] public section

/-! Algorithm build at level zero. The first counter bounds all iterations,
the second bounds only those adding a set. No test of a private input is
used for any of the public choices. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Base
open Finset Classical
open StabGen (Tree Checked Labels)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slot_len)
open Lemmata.PerfectComm (Perfect)

variable {α : Type} [Fintype α] [StabGen.Labels α] {G : SimpleGraph α}
  {U V : Finset α} {w : α → ℝ} {e u m n : ℕ} {l : Logbook α}

def walk (G : SimpleGraph α) (w : α → ℝ) (W : ℝ) (u e : ℕ) :
    ℕ → Finset α → Logbook α → Tree α (Report α)
  | 0,U,l => .done U (∅,clip U l)
  | i+1,U,l =>
    let z := weight w 1 (u+20) l
    if W/2^u < Weighted.mass z U then
      let c := Cut.find G z U
      let f := c.2.1
      let T := c.2.2.1 ∩ U
      let Y := c.2.2.2 ∩ U
      if c.1 then
        (pair U f T Y).bind fun Z _ => walk G w W u e i Z l
      else
        let F := color G f
        let q := Weighted.mass z U / 2^(e+(u+20))
        (Index.query F f U T z (Weighted.mass z U) (e+(u+20)) 20).bind fun Z _ =>
          walk G w W u e i Z ((f,StabGen.High.cold F z T q)::l)
    else .done U (∅,clip U l)

omit [Fintype α] [StabGen.Labels α] in
lemma halt (nn : NN w) (pw : 0 < Weighted.mass w V) (sub : U ⊆ V) (len : l.length ≤ m)
    (log : Logged G w (Weighted.mass w V / 2^e) l)
    (small : Weighted.mass (weight w 1 (u+20) l) U ≤ Weighted.mass w V / 2^u) :
    Valid G w V m 1 u e 0 U (∅,clip U l) := by
  have ok : StabGen.Stage G w V m 1 u e (U \ ∅) l := by
    rw [sdiff_empty]
    exact ⟨fun f => (slot_len l f).trans len,log,(damp_weight ..).trans small⟩
  simpa only [sdiff_empty] using Valid.make pw nn sub (empty_subset _) (le_refl 0) ok

theorem walk_ok (pg : Perfect G) (nn : NN w) (pw : 0 < Weighted.mass w V)
    (sub : U ⊆ V) (len : l.length ≤ m) (log : Logged G w (Weighted.mass w V / 2^e) l)
    (progress : Budget (Weighted.mass w V / 2^u) (Weighted.mass (weight w 1 (u+20) l) U) n (m-l.length)) :
    Checked G U (n+(m-l.length)*H (e+(u+20)) 20) (walk G w (Weighted.mass w V) u e n U l)
      (Valid G w V m 1 u e 0) := by
  induction n generalizing U l with
  | zero =>
    rw [walk]
    exact .done (halt nn pw sub len log (by simpa using progress.steps))
  | succ n ih =>
    let z := weight w 1 (u+20) l
    rw [walk]
    dsimp only
    by_cases active : Weighted.mass w V / 2^u < Weighted.mass z U
    · have enough : l.length < m := by
        by_contra! h
        exact active.not_ge (by simpa [Nat.sub_eq_zero_of_le h] using progress.slots)
      have nz := weight_nn nn 1 (u+20) l
      have p := (div_pos pw (by positivity)).trans active
      have choice := Cut.weighted_cut (no5_of_perfect pg) nz p
      rw [ite_eq_left active]
      generalize hc : Cut.find G (weight w 1 (u+20) l) U = c at choice ⊢
      unfold Cut.Result at choice
      dsimp only at choice
      by_cases pure : c.1 = true
      · rw [ite_eq_left pure] at choice
        rw [ite_eq_left pure]
        apply (pair_ok inter_subset_right inter_subset_right choice.1 choice.2.1 choice.2.2).thenDo
          (n:=n+(m-l.length)*H (e+(u+20)) 20) (by omega)
        intro Y yu _ gain
        exact ih (yu.trans sub) len log (progress.pair p.le gain)
      · rw [ite_eq_right pure] at choice
        rw [ite_eq_right pure]
        obtain ⟨low,step⟩ := index_ok pg nn inter_subset_right sub rfl active choice.1
          choice.2.1 choice.2.2 e
        have rem : m - l.length = (m-(l.length+1))+1 := by omega
        have cost : H (e+(u+20)) 20 + (n+(m-(l.length+1))*H (e+(u+20)) 20) ≤
            n+1+(m-l.length)*H (e+(u+20)) 20 := by
          rw [rem,Nat.succ_mul (m-(l.length+1))]
          omega
        apply step.thenDo cost
        intro Y yu B gain
        rw [rem] at progress
        let C := StabGen.High.cold (color G c.2.1) z (c.2.2.1 ∩ U)
          (Weighted.mass z U / 2^(e+(u+20)))
        exact ih (l:=(c.2.1,C)::l) (yu.trans sub) (by simpa using enough)
          (log.cons low) (progress.index p.le gain)
    · rw [ite_eq_right active]
      exact .done (halt nn pw sub len log (le_of_not_gt active))

def build (G : SimpleGraph α) (u : ℕ) : Routine α := fun V w =>
  if 0 < Weighted.mass w V then
    walk G w (Weighted.mass w V) u (sparsity u (width u)) (2^21*u) V []
  else .done V (∅,[])

/-- Lemma base, including the zero-total convention and the exact message budget. -/
theorem base (pg : Perfect G) (u : ℕ) :
    Stage G (listSize u) 1 u (sparsity u (width u)) 0 (initialCost u) (build G u) := by
  intro V w nn
  unfold build
  split
  next pw =>
    rw [← initial_bits]
    have start := Budget.start (nn.pos V) u
    apply walk_ok (l:=[]) (U:=V) (m:=listSize u) (n:=2^21*u) pg nn pw le_rfl
      (Nat.zero_le _) (by simp [Logged])
    simpa only [List.length_nil,Nat.sub_zero,weight_nil nn] using start
  next zero =>
    exact .done (Valid.empty (le_antisymm (le_of_not_gt zero) (nn.pos V)))

end Lemmata.PerfectComm.Paper.Base
