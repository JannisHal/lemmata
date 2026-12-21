module

public import Lemmata.RLModelMismatch.Proof.Policy
public import Lemmata.RLModelMismatch.Proof.Example

@[expose] public section

namespace Lemmata.RLModelMismatch.NominalExample

open Function
open SignedExample (two nominal zeroRows support_zero)

noncomputable section

/-- At the decision state 0, `false` is free and risky; `true` is safe.
Both actions are identical at the absorbing bad state 1. -/
def simulator (m : ℝ) : Simulator (Fin 2) Bool where
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun (s, a) => if s = 0 then (if a then m / 4 else 0) else m
  nominal := fun i => nominal i.1
  nominal_prob := fun i => SignedExample.model.nominal_prob (i.1, ())

def jump : StateValues (Fin 2) := two (-1) 1

def offsets (i : Fin 2 × Bool) : RowSet (Fin 2) :=
  if i = (0, false) then ⟨{0, jump}, ⟨0, by simp⟩, isCompact_singleton.insert _⟩ else zeroRows

/-- Nature can replace the risky self-loop by a jump to state 1. The proxy is exact. -/
def robust (m : ℝ) : Uncertainty (simulator m) where
  trueOffsets := offsets
  proxyOffsets := offsets
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    intro i u hu
    by_cases h : i = (0, false)
    · subst i
      simp only [offsets, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · rw [add_zero]; exact (simulator m).nominal_prob _
      · have he : (simulator m).nominal (0, false) + jump = nominal 1 := by
          funext j
          by_cases hj : j = 0 <;> norm_num [simulator, nominal, jump, two, hj]
        rw [he]
        exact (simulator m).nominal_prob (1, false)
    · have he : u = 0 := by simpa [offsets, h, zeroRows] using hu
      rw [he, add_zero]; exact (simulator m).nominal_prob _

def unprotected (m : ℝ) : Uncertainty (simulator m) where
  trueOffsets := fun _ => zeroRows
  proxyOffsets := fun _ => zeroRows
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    intro i u hu
    have he : u = 0 := by simpa [zeroRows] using hu
    rw [he, add_zero]; exact (simulator m).nominal_prob _

/-- Risky, safe and bad-state entries. -/
def table (r s b : ℝ) : QTable (Fin 2) Bool :=
  fun (i, a) => if i = 0 then (if a then s else r) else b

private lemma greedy_table (r s b : ℝ) : greedyValues (table r s b) = two (min r s) b := by
  funext i
  obtain ⟨a, ha⟩ := exists_greedy_action (table r s b) i
  have hf := greedyValues_le (table r s b) i false
  have ht := greedyValues_le (table r s b) i true
  by_cases hi : i = 0
  · subst i
    refine le_antisymm (le_min hf ht) ?_
    rw [← ha]
    cases a <;> simp [table, two]
  · rw [← ha]; simp [table, two, hi]

private lemma risk_support (v : StateValues (Fin 2)) :
    (offsets (0, false)).support v = max 0 (v 1 - v 0) := by
  have he : rowDot jump v = v 1 - v 0 := by
    norm_num [rowDot, Fin.sum_univ_two, jump, two]; ring
  apply le_antisymm
  · apply RowSet.support_le
    intro p hp
    simp only [offsets, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · simp [rowDot]
    · rw [he]; exact le_max_right ..
  · apply max_le
    · simpa [rowDot] using (offsets (0, false)).dot_le_support v (p := 0) (by simp [offsets])
    · rw [← he]; exact RowSet.dot_le_support _ _ (by simp [offsets])

private lemma nominal_fixed {m : ℝ} (hm : 0 < m) :
    (unprotected m).robustQ = table 0 (m / 4) (2 * m) := by
  symm
  apply (unprotected m).true_q_contracting.fixedPoint_unique
  funext ia
  obtain ⟨i, a⟩ := ia
  unfold Simulator.bellmanQ
  rw [greedy_table, min_eq_left (by positivity), Simulator.bellmanRows_apply]
  by_cases hi : i = 0 <;> cases a <;>
    norm_num [unprotected, simulator, table, support_zero, rowDot, Fin.sum_univ_two,
      nominal, two, hi] <;> ring

private lemma robust_fixed {m : ℝ} (hm : 0 < m) :
    (robust m).robustQ = table m (m / 2) (2 * m) := by
  symm
  apply (robust m).true_q_contracting.fixedPoint_unique
  funext ia
  obtain ⟨i, a⟩ := ia
  unfold Simulator.bellmanQ
  rw [greedy_table, min_eq_right (by linarith), Simulator.bellmanRows_apply]
  change _ + _ * (_ + (offsets (i, a)).support _) = _
  by_cases hi : i = 0
  · subst i
    cases a
    · rw [risk_support]
      norm_num [simulator, table, rowDot, Fin.sum_univ_two, nominal, two]
      rw [max_eq_right (by linarith)]; ring
    · norm_num [offsets, simulator, table, support_zero, rowDot, Fin.sum_univ_two, nominal, two]
      ring
  · cases a <;> norm_num [offsets, simulator, table, support_zero, rowDot, Fin.sum_univ_two,
      nominal, two, hi] <;> ring

private lemma risk_value {m : ℝ} (hm : 0 < m) :
    (robust m).policyValue (fun _ => false) = two m (2 * m) := by
  symm
  apply ((robust m).true_policy_contracting (fun _ => false)).fixedPoint_unique
  funext i
  unfold Simulator.bellmanPolicy
  rw [Simulator.bellmanRows_apply]
  change _ + _ * (_ + (offsets (i, false)).support _) = _
  by_cases hi : i = 0
  · subst i
    rw [risk_support]
    norm_num [simulator, rowDot, Fin.sum_univ_two, nominal, two]
    rw [max_eq_right (by linarith)]; ring
  · norm_num [offsets, simulator, support_zero, rowDot, Fin.sum_univ_two, nominal, two, hi]
    ring

/-- Remark 3.5: the nominal greedy action is strictly suboptimal even at zero proxy
mismatch. Its true policy loss scales with the cost parameter. -/
theorem nominal_policy_loss {m : ℝ} (hm : 0 < m) :
    (robust m).beta = 0 ∧
    (unprotected m).robustQ = table 0 (m / 4) (2 * m) ∧
    (robust m).robustQ = table m (m / 2) (2 * m) ∧
    IsGreedy (fun _ => false) (unprotected m).robustQ ∧
    IsGreedy (fun _ => true) (robust m).robustQ ∧
    (robust m).policyValue (fun _ => false) 0 - greedyValues (robust m).robustQ 0 = m / 2 := by
  refine ⟨(robust m).beta_zero_iff.mpr (fun _ => rfl), nominal_fixed hm, robust_fixed hm, ?_, ?_, ?_⟩
  · rw [nominal_fixed hm]
    intro i
    rw [greedy_table, min_eq_left (by positivity)]
    rfl
  · rw [robust_fixed hm]
    intro i
    rw [greedy_table, min_eq_right (by linarith)]
    rfl
  · rw [risk_value hm, robust_fixed hm, greedy_table, min_eq_right (by linarith)]
    simp [two]; ring

/-- The safe row has no uncertainty, but differing continuation values change its Q-factor. -/
theorem safe_row_counterexample {m : ℝ} (hm : 0 < m) :
    ((robust m).proxyOffsets (0, true)).support (greedyValues (robust m).robustQ) = 0 ∧
    |(unprotected m).robustQ (0, true) - (robust m).robustQ (0, true)| = m / 4 ∧ 0 < m / 4 := by
  refine ⟨support_zero _, ?_, by positivity⟩
  rw [nominal_fixed hm, robust_fixed hm]
  change |m / 4 - m / 2| = m / 4
  rw [abs_of_neg (by linarith)]; ring

end
end Lemmata.RLModelMismatch.NominalExample
