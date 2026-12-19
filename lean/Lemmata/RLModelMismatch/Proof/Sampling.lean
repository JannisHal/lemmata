module

public import Lemmata.RLModelMismatch.Proof.Bellman

@[expose] public section

namespace Lemmata.RLModelMismatch

open scoped BigOperators

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

namespace Simulator

variable (M : Simulator S A) (U : S × A → RowSet S)

/-- Under the nominal next-state law, the mean sampled target is the proxy Bellman target
when `U` supplies the proxy offsets. This is a finite-sum identity at a fixed table. -/
theorem sampleTarget_mean (q : QTable S A) (i : S × A) :
    (∑ j, M.nominal i j * M.sampleTarget U q i j) = M.bellmanQ U q i := by
  let p := M.nominal i
  let v := greedyValues q
  calc
    (∑ j, M.nominal i j * M.sampleTarget U q i j) =
        (∑ j, p j) * (M.cost i + M.discount * (U i).support v) +
          M.discount * ∑ j, p j * v j := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change p j * (M.cost i + M.discount * ((U i).support v + v j)) = _
      ring
    _ = M.bellmanQ U q i := by
      have hp : ∑ j, p j = 1 := (M.nominal_prob i).2
      change _ = M.bellmanRows U v i
      rw [hp, one_mul, M.bellmanRows_apply, rowDot]
      ring

/-- The mean of a single sampled coordinate update is the corresponding relaxed Bellman step. -/
theorem sampleUpdate_mean (step : ℝ) (q : QTable S A) (i : S × A) :
    (∑ j, M.nominal i j * M.sampleUpdate U step q i j) =
      (1 - step) * q i + step * M.bellmanQ U q i := by
  calc
    (∑ j, M.nominal i j * M.sampleUpdate U step q i j) =
        (∑ j, M.nominal i j) * ((1 - step) * q i) + step * ∑ j, M.nominal i j * M.sampleTarget U q i j := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold sampleUpdate
      ring
    _ = _ := by rw [(M.nominal_prob i).2, one_mul, M.sampleTarget_mean]

/-- Centering the target by its mean eliminates the confidence-region support term exactly. -/
lemma sampleTarget_sub_bellmanQ (q : QTable S A) (i : S × A) (next : S) :
    M.sampleTarget U q i next - M.bellmanQ U q i =
      M.discount * (greedyValues q next - rowDot (M.nominal i) (greedyValues q)) := by
  change M.sampleTarget U q i next - M.bellmanRows U (greedyValues q) i = _
  rw [M.bellmanRows_apply]
  unfold sampleTarget
  ring

/-- A uniform norm-relative bound on the centered target at each possible next state. -/
theorem abs_centeredTarget_le (q : QTable S A) (i : S × A) (next : S) :
    |M.sampleTarget U q i next - M.bellmanQ U q i| ≤ 2 * M.discount * ‖q‖ := by
  let v := greedyValues q
  have hv : |v next| ≤ ‖q‖ :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v next : |v next| ≤ ‖v‖).trans
      (norm_greedyValues_le q)
  have hm := abs_rowDot_le (M.nominal i) v
  rw [rowL1_eq_one (M.nominal_prob i), one_mul] at hm
  have hdiff : |v next - rowDot (M.nominal i) v| ≤ ‖q‖ + ‖q‖ := by
    apply (show |v next - rowDot (M.nominal i) v| ≤ |v next| + |rowDot (M.nominal i) v| from
      by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v next) (-rowDot (M.nominal i) v)).trans
    exact add_le_add hv (hm.trans (norm_greedyValues_le q))
  rw [M.sampleTarget_sub_bellmanQ, abs_mul, abs_of_nonneg M.discount_nonneg]
  calc
    _ ≤ M.discount * (‖q‖ + ‖q‖) := mul_le_mul_of_nonneg_left hdiff M.discount_nonneg
    _ = _ := by ring

end Simulator

end Lemmata.RLModelMismatch
