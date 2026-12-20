module

public import Lemmata.RL.Defs

@[expose] public section

namespace Lemmata.RL

open scoped BigOperators

variable {S : Type*} [Fintype S]

lemma rowDot_add_left (p u v : StateValues S) : rowDot (p + u) v = rowDot p v + rowDot u v := by
  simp only [rowDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma rowDot_sub_left (p u v : StateValues S) : rowDot (p - u) v = rowDot p v - rowDot u v := by
  simp only [rowDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma rowDot_sub_right (p v w : StateValues S) : rowDot p (v - w) = rowDot p v - rowDot p w := by
  simp only [rowDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma rowDot_mono_right {p v w : StateValues S} (hp : ∀ j, 0 ≤ p j) (hvw : v ≤ w) :
    rowDot p v ≤ rowDot p w :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvw j) (hp j)

lemma continuous_rowDot_left (v : StateValues S) : Continuous (fun p => rowDot p v) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const

lemma rowL1_nonneg (p : StateValues S) : 0 ≤ rowL1 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma rowL1_neg (p : StateValues S) : rowL1 (-p) = rowL1 p := by
  simp [rowL1]

lemma rowL1_add_le (p u : StateValues S) : rowL1 (p + u) ≤ rowL1 p + rowL1 u := by
  rw [rowL1, rowL1, rowL1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le (p j) (u j)

lemma rowL1_eq_one {p : StateValues S} (hp : IsProbabilityRow p) : rowL1 p = 1 := by
  simp [rowL1, abs_of_nonneg, hp.1, hp.2]

lemma rowL1_le_card_mul_norm (p : StateValues S) : rowL1 p ≤ (Fintype.card S : ℝ) * ‖p‖ := by
  calc
    rowL1 p ≤ ∑ _j : S, ‖p‖ :=
      Finset.sum_le_sum fun j _ => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p j
    _ = _ := by simp

lemma continuous_rowL1 : Continuous (rowL1 (S := S)) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).abs

/-- Duality of the sum-of-absolute-values norm and the sup norm, including signed rows. -/
theorem abs_rowDot_le (p v : StateValues S) : |rowDot p v| ≤ rowL1 p * ‖v‖ := by
  calc
    |rowDot p v| ≤ ∑ j, |p j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |p j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j, |p j| * ‖v‖ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
        (abs_nonneg _)
    _ = rowL1 p * ‖v‖ := (Finset.sum_mul ..).symm

end Lemmata.RL
