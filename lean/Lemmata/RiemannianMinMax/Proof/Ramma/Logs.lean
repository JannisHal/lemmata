module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Rates

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

noncomputable section Logs

private def bump (e : ℝ) := Real.logb 2 e⁻¹

private theorem bump_nonneg {e : ℝ} (he : 0 < e) (h : e ≤ 1) : 0 ≤ bump e :=
  Real.logb_nonneg (by norm_num) ((one_le_inv₀ he).mpr h)

private theorem bump_sq (e : ℝ) : bump (e^2) = 2*bump e := by
  unfold bump; rw [← inv_pow,Real.logb_pow]; norm_num

private theorem binary {e : ℝ} (he : 0 < e) (h : e ≤ 1) (x : ℝ) :
    Real.logb 2 (x/e) ≤ Real.logb 2 x + bump e := by
  rw [div_eq_mul_inv]
  by_cases hx : x = 0
  · rw [hx,zero_mul]; exact le_add_of_nonneg_right (bump_nonneg he h)
  exact (Real.logb_mul hx (inv_ne_zero he.ne')).le

private theorem natural {e : ℝ} (he : 0 < e) (h : e ≤ 1) (x : ℝ) :
    Real.log (x/e) ≤ Real.log x + bump e := by
  rw [div_eq_mul_inv]
  by_cases hx : x = 0
  · rw [hx,zero_mul]; exact le_add_of_nonneg_right (bump_nonneg he h)
  rw [Real.log_mul hx (inv_ne_zero he.ne')]
  apply add_le_add_right
  have h₀ := Real.log_nonneg ((one_le_inv₀ he).mpr h)
  rw [bump,← Real.log_div_log,le_div_iff₀ (Real.log_pos (by norm_num))]
  exact mul_le_of_le_one_right h₀ (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

private theorem max_bound {x y z u v : ℝ} (hx : x ≤ u + z) (hy : y ≤ v + z) :
    max x y ≤ max u v + z := by rw [← max_add_add_right]; exact max_le_max hx hy

private theorem mirror_log {e : ℝ} (he : 0 < e) (h : e ≤ 1) (γ D ε : ℝ) :
    mirrorLog γ D (ε*e) ≤ mirrorLog γ D ε + bump e := by
  unfold mirrorLog; rw [← mul_assoc,← div_div]; exact binary he h _

private theorem accuracy_mul (a b : Scale) (L ε e : ℝ) :
    accuracy a b L (ε*e) = accuracy a b L ε * e^2 := by unfold accuracy target; ring

private theorem tolerance_mul (γ μ ξ ε e : ℝ) :
    tolerance γ μ ξ (ε*e) = tolerance γ μ ξ ε * e := by unfold tolerance riemaconSCTolerance; ring

private theorem request_mul (a b : Scale) (L ξ γ ε e : ℝ) :
    request a b L ξ γ (ε*e) = request a b L ξ γ ε * e^2 := by
  unfold request; rw [accuracy_mul,tolerance_mul]

private theorem alternating_log {e : ℝ} (he : 0 < e) (h : e ≤ 1) (D w B ε : ℝ) :
    alternatingLog D w B (ε*e) ≤ alternatingLog D w B ε + 2*bump e := by
  unfold alternatingLog
  rw [show ε*e/(2*B) = ε/(2*B)*e by ring,mul_pow,← div_div,← bump_sq]
  exact binary (by positivity) (pow_le_one₀ he.le h) _

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [Lemmata.Riemannian.GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [Lemmata.Riemannian.GeodesicSpace N S] {D ξ : ℝ}

private theorem response_log {e : ℝ} (he : 0 < e) (h : e ≤ 1) (A : Domain M D ξ) (a : Scale) (ε : ℝ) :
    responseLog A a (ε*e) ≤ responseLog A a ε + bump e := by
  apply max_bound (mirror_log he h _ _ _)
  rw [tolerance_mul,← div_div]; exact natural he h _

private theorem level_log {e : ℝ} (he : 0 < e) (h : e ≤ 1) (A : Domain M D ξ) (a b : Scale) (L γ ε : ℝ) :
    levelLog A a b L γ (ε*e) ≤ levelLog A a b L γ ε + 2*bump e := by
  dsimp only [levelLog]
  rw [accuracy_mul,← bump_sq]
  have he' : 0 < e^2 := by positivity
  have hh := pow_le_one₀ he.le h (n := 2)
  exact max_bound (mirror_log he' hh _ _ _) (response_log he' hh _ _ _)

private theorem primal_log {e : ℝ} (he : 0 < e) (h : e ≤ 1) (A : Domain M D ξ) (B : Domain N D ξ)
    (F : Game T S) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (σ : ℝ) :
    primalLog A B F hγ hη (σ*e) ≤ primalLog A B F hγ hη σ + 4*bump e := by
  dsimp only [primalLog]
  rw [request_mul]
  apply max_bound
  · exact (level_log he h _ _ _ _ _ _).trans (by linarith only [bump_nonneg he h])
  · apply (alternating_log (by positivity : 0 < e^2) (pow_le_one₀ he.le h) _ _ _ _).trans
    rw [bump_sq]; exact le_of_eq (by ring)

/-- Shrinking the target by a factor `e` costs at most eight additional binary
log units per bit of precision, even with zero diameter. -/
theorem total_log (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (ε : ℝ) {e : ℝ} (he : 0 < e) (h : e ≤ 1) :
    totalLog A B F hγ hη (ε*e) ≤ totalLog A B F hγ hη ε + 8*Real.logb 2 e⁻¹ := by
  dsimp only [totalLog]
  rw [request_mul]
  have hb : 0 ≤ 8*bump e := mul_nonneg (by norm_num) (bump_nonneg he h)
  apply max_bound (le_add_of_nonneg_right hb)
  apply max_bound
  · exact (level_log he h _ _ _ _ _ _).trans (by linarith only [hb])
  · apply (primal_log (by positivity : 0 < e^2) (pow_le_one₀ he.le h) _ _ _ _ _ _).trans
    rw [bump_sq]; exact le_of_eq (by ring)

theorem weak_log (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (ρ ε : ℝ) {e : ℝ} (he : 0 < e) (h : e ≤ 1) :
    weakLog A B F hγ hη ρ (ε*e) ≤ weakLog A B F hγ hη ρ ε + 8*Real.logb 2 e⁻¹ := by
  dsimp only [weakLog]
  rw [show weakTolerance γ ρ (ε*e) = weakTolerance γ ρ ε * e^2 by unfold weakTolerance; ring]
  have hb : 0 ≤ 8*bump e := mul_nonneg (by norm_num) (bump_nonneg he h)
  apply max_bound (le_add_of_nonneg_right hb)
  apply (primal_log (by positivity : 0 < e^2) (pow_le_one₀ he.le h) _ _ _ _ _ _).trans
  rw [bump_sq]; exact le_of_eq (by ring)

end Logs
end Lemmata.RiemannianMinMax.Ramma
