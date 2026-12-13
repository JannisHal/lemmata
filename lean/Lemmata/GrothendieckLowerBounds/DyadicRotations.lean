module

public import Lemmata.GrothendieckLowerBounds.FourRotations

public section

namespace Lemmata.GrothendieckLowerBounds

open Finset

/-- Descend from a high mean to a single high orientation, keeping every
intermediate mean above the same threshold. Levels count doublings. -/
theorem dyadic_path (F : ℕ → ℕ → ℝ) (u : ℝ) (n i : ℕ)
    (hs : ∀ d < n, ∀ j, 2 * F (d + 1) j ≤ F d (2 * j) + F d (2 * j + 1))
    (hi : u < F n i) :
    ∃ p : ℕ → ℕ, p n = i ∧ (∀ d ≤ n, u < F d (p d)) ∧
      ∀ d < n, p d = 2 * p (d + 1) ∨ p d = 2 * p (d + 1) + 1 := by
  induction n generalizing i with
  | zero =>
    refine ⟨fun _ => i, rfl, ?_, ?_⟩
    · intro d hd
      obtain rfl : d = 0 := by omega
      exact hi
    · intro d hd
      omega
  | succ n ih =>
    obtain ⟨j, hj, hj'⟩ : ∃ j, (j = 2 * i ∨ j = 2 * i + 1) ∧ u < F n j := by
      by_cases h : u < F n (2 * i)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, by linarith only [hi, h, hs n (by omega) i]⟩
    obtain ⟨p, hp, hh, hd⟩ := ih j (fun d h => hs d (by omega)) hj'
    refine ⟨fun d => if d = n + 1 then i else p d, ite_eq_left rfl, ?_, ?_⟩
    · intro d h
      by_cases he : d = n + 1
      · subst d
        simpa using hi
      · simp only [ite_eq_right he]
        exact hh d (by omega)
    · intro d h
      by_cases he : d = n
      · subst d
        simpa [hp] using hj
      · have h₁ : d ≠ n + 1 := by omega
        have h₂ : d + 1 ≠ n + 1 := by omega
        simp only [ite_eq_right h₁, ite_eq_right h₂]
        exact hd d (by omega)

/-- Absolute value on an uncertain column is bounded by the secant.
Multiplying by the radius avoids division. -/
theorem dyadic_secant {b x v : ℝ} (hb : |b| ≤ v) (hx : |x| ≤ v) :
    v * |b + x| ≤ v ^ 2 + b * x := by
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  rcases le_total 0 (b + x) with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbu) (sub_nonneg.mpr hxu)]
  · rw [abs_of_nonpos h]
    have hb' : 0 ≤ v + b := by linarith only [hbl]
    have hx' : 0 ≤ v + x := by linarith only [hxl]
    nlinarith only [mul_nonneg hb' hx']

/-- The same energy vector is available for all intervals. The coefficient
on degree one is x, and y bounds every remaining coefficient. -/
theorem dyadic_energy {n : ℕ} (p β : Fin n → ℝ) {z x y : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hβ : ∀ i, β i ≤ y) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hu : z ≤ 3 / 4) (ht : z + ∑ i, p i ≤ 1) :
    x * z + ∑ i, β i * p i ≤ y + 3 / 4 * max 0 (x - y) := by
  have h : ∑ i, β i * p i ≤ y * ∑ i, p i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hβ i) (hp i)
  have hd : z * (x - y) ≤ 3 / 4 * max 0 (x - y) :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hz).trans
      (mul_le_mul_of_nonneg_right hu (le_max_left 0 (x - y)))
  linarith only [h, hd, mul_le_mul_of_nonneg_left ht hy]

/-- Passing the cap threshold forces the same signing into the coarse search.
The two errors come from rounding the new rows and the filtered terms. -/
theorem dyadic_coarse {x y z r : ℝ} (hx : 0.692350 < x)
    (hr : 1.000206071 ≤ r) (he : r * x - z ≤ 0.0000000001)
    (hw : z - y ≤ 0.00004950) : 0.692406 < y := by
  have h : 0 ≤ x := by linarith only [hx]
  linarith only [he, hw, hx, mul_le_mul_of_nonneg_right hr h]

/-- Scalar conclusion of the latitude calculation, given its three bounds. -/
theorem dyadic_endpoint {M a b e : ℝ} (ha : a ≤ 0.998182929538)
    (hb : b ≤ 0.001765159846) (he : e ≤ 0.000041832641)
    (hM : M ≤ max 0.691273 (a * 0.692350000006 + b * M + e)) :
    M < 0.692355902752 := by
  rcases le_max_iff.mp hM with small | large
  · linarith only [small]
  by_contra! h
  have pos : 0 ≤ M := by linarith only [h]
  linarith only [large, ha, he, h, mul_le_mul_of_nonneg_right hb pos]

private theorem dyadic_transfer {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M r s t : ℝ} (hM : M ≤ 0.692355902752)
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hs : 0 ≤ s) (hr : s ≤ r) (ht : t * 0.692355902752 < s ^ 2)
    (hQ : r ^ 2 ≤ vectorObj H x y) : GrothendieckLowerBound 3 t := by
  refine ⟨n, m, H, 0.692355902752, by norm_num, fun d hd => (hc d hd).trans hM,
    x, y, hx, hy, ?_⟩
  exact (ht.trans_le (pow_le_pow_left₀ hs hr 2)).trans_le hQ

/-- A finite witness with the score bounds from the order-900 rule. -/
theorem order_three_dyadic_grid {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M r : ℝ} (hM : M ≤ 0.692355902752)
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hr : 0.999996434097824 ≤ r) (hQ : r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 1.44433356346 :=
  dyadic_transfer H x y hM hc hx hy (by norm_num) hr (by norm_num) hQ

/-- Transfer from the dyadic rotation and quadrature hypotheses. -/
theorem order_three_dyadic {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M a b e r : ℝ} (ha : a ≤ 0.998182929538)
    (hb : b ≤ 0.001765159846) (he : e ≤ 0.000041832641)
    (hM : M ≤ max 0.691273 (a * 0.692350000006 + b * M + e))
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hr : 1 - 1 / (10 : ℝ) ^ 12 ≤ r) (hQ : r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 1.44434386422 :=
  dyadic_transfer H x y (dyadic_endpoint ha hb he hM).le hc hx hy (by norm_num) hr
    (by norm_num) hQ

end Lemmata.GrothendieckLowerBounds
