module

public import Lemmata.GrothendieckLowerBounds.PairedRotations

public section

namespace Lemmata.GrothendieckLowerBounds

open Finset

/-- Row diagonal dominance certifies a quadratic inequality on all sign vectors.
The residual does not need to be symmetric for this particular conclusion. -/
theorem signed_dominance {n : ℕ} (R : BellMatrix n n) (a : Fin n → ℝ)
    (ha : IsSign a) (hR : ∀ i, ∑ j, |R i j| ≤ 2 * R i i) :
    0 ≤ ∑ i, ∑ j, R i j * a i * a j := by
  refine sum_nonneg fun i _ => ?_
  have step (j : Fin n) : (if i = j then 2 * R i i else 0) ≤
      |R i j| + R i j * a i * a j := by
    split
    · rename_i h
      subst j
      have hsq : a i * a i = 1 := by
        rw [← sq, ← sq_abs, ha i, one_pow]
      rw [mul_assoc, hsq, mul_one]
      linarith only [le_abs_self (R i i)]
    · have h := neg_le_abs (R i j * a i * a j)
      rw [abs_mul, abs_mul, ha i, ha j, mul_one, mul_one] at h
      linarith only [h]
  have h := sum_le_sum (s := univ) (fun j _ => step j)
  rw [sum_add_distrib] at h
  simp only [sum_ite_eq, mem_univ, ite_true] at h
  linarith only [h, hR i]

/-- The arc crossing and Legendre estimates bound the energy W in
the high degrees. B is the squared degree-one moment. -/
theorem arc_energy {B W A : ℝ} (h : 1.18 * W ≤ A)
    (hu : A ≤ 42 * 0.020001 / 3.14) (he : B + W ≤ 1) :
    4.4 * W < 1 ∧ B + (1 + 0.371 * 4.4) * W ≤ 1.371 := by
  constructor <;> linarith only [h, hu, he]

/-- The score on the coarse grid is y. The difference x - y includes
the adjustment to the first harmonic and the high-degree error. -/
theorem unlisted_rotation {x y : ℝ} (hcoarse : y ≤ 0.69272)
    (herror : x - y < 0.00004578) : x < 0.69276578 := by
  linarith only [hcoarse, herror]

/-- A maximizing companion sign must pass every price test. -/
theorem rotation_price {m : ℕ} (H G g : Fin m → ℝ) {U p q s : ℝ}
    (hg : ∀ j, |g j| ≤ 1) (high : U < ∑ j, H j * g j)
    (hp : 0 < p) (hq : 0 ≤ q) (hs : 0 ≤ s * ∑ j, G j * g j) :
    p * U < ∑ j, |p * H j + q * (s * G j)| := by
  have h : p * U < p * (∑ j, H j * g j) + q * (s * ∑ j, G j * g j) :=
    lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_left high hp) (mul_nonneg hq hs)
  apply lt_of_lt_of_le h
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc p, ← mul_assoc s, ← mul_assoc q, ← add_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg j)

/-- If no opposite pair with a specified high member can witness a
violation, the average of all four scores is at most the cutoff. -/
theorem four_rotation_split {a b c d u : ℝ}
    (ha : u < a → 2 * u < a + c → a + b + c + d ≤ 4 * u)
    (hb : u < b → 2 * u < b + d → a + b + c + d ≤ 4 * u)
    (hc : u < c → 2 * u < a + c → a + b + c + d ≤ 4 * u)
    (hd : u < d → 2 * u < b + d → a + b + c + d ≤ 4 * u) :
    a + b + c + d ≤ 4 * u := by
  by_cases h : 2 * u < a + c
  · rcases lt_or_ge u a with h' | h'
    · exact ha h' h
    · exact hc (by linarith only [h, h']) h
  by_cases k : 2 * u < b + d
  · rcases lt_or_ge u b with k' | k'
    · exact hb k' k
    · exact hd (by linarith only [k, k']) k
  linarith only [h, k]

/-- The good-axis bound after the change of filter, including the
meridian and coefficient errors. -/
theorem four_rotation_gain {r : ℝ} (hr : 1.00020607187411 ≤ r) :
    0.69276578 / r + 0.000000000005 < 0.692623049876 := by
  have pos : 0 < r := by linarith only [hr]
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ pos]
  linarith only [hr]

/-- The exceptional-axis contribution can be absorbed at the new endpoint. -/
theorem four_rotation_endpoint {M a b e : ℝ} (ha : a ≤ 0.998000008261)
    (hb : b ≤ 0.001975696112) (he : e ≤ 0.000025436144)
    (hM : M ≤ max 0.692600 (a * 0.692623049876 + b * M + e)) :
    M < 0.692631675353 := by
  rcases le_max_iff.mp hM with small | large
  · linarith only [small]
  by_contra! h
  have pos : 0 ≤ M := by linarith only [h]
  linarith only [large, ha, he, h, mul_le_mul_of_nonneg_right hb pos]

private theorem four_transfer {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M r s t : ℝ} (hM : M ≤ 0.692631675353)
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hs : 0 ≤ s) (hr : s ≤ r) (ht : t * 0.692631675353 < s ^ 2)
    (hQ : r ^ 2 ≤ vectorObj H x y) : GrothendieckLowerBound 3 t := by
  refine ⟨n, m, H, 0.692631675353, by norm_num, fun d hd => (hc d hd).trans hM,
    x, y, hx, hy, ?_⟩
  exact (ht.trans_le (pow_le_pow_left₀ hs hr 2)).trans_le hQ

/-- The order-900 finite witness, conditional on its score bounds. -/
theorem order_three_four_grid {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M r : ℝ} (hM : M ≤ 0.692631675353)
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hr : 0.999996434097824 ≤ r) (hQ : r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 1.4437584993 :=
  four_transfer H x y hM hc hx hy (by norm_num) hr (by norm_num) hQ

/-- The four-rotation estimates imply the new strict lower bound.
The hypotheses on spherical integration and quadrature are external. -/
theorem order_three_four {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M a b e r : ℝ} (ha : a ≤ 0.998000008261)
    (hb : b ≤ 0.001975696112) (he : e ≤ 0.000025436144)
    (hM : M ≤ max 0.692600 (a * 0.692623049876 + b * M + e))
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hr : 1 - 1 / (10 : ℝ) ^ 12 ≤ r) (hQ : r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 1.443768796 :=
  four_transfer H x y (four_rotation_endpoint ha hb he hM).le hc hx hy (by norm_num) hr
    (by norm_num) hQ

end Lemmata.GrothendieckLowerBounds
