module

public import Lemmata.RiemannianStronglyConvexSets.Proof.Models

@[expose] public section

/-!
# The sphere: exponential maps, residuals and the exit time of a cap

On caps, which have no exponential map, geodesic strong convexity does not give double geodesic
strong convexity. On the whole sphere the residual of the exponential map operator does not
vanish at `u = 0` for vectors of length `2 π`, so no cubic bound for all tangent vectors holds.
The exit time of a great circle from a cap, which the linear minimization oracle of Section 9
needs, is `2 arctan((b + √(a² + b² - c²)) / (a + c))` with `c = cos r`; with the printed
`c = 1 - 2 sin(r/2)` the formula is wrong already at the center of the cap.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian Lemmata.ConstantCurvature Real
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Completeness is needed in Proposition 4.3.** In a cap, the whole cap is geodesically
`α`-strongly convex for every `α`, but for two distinct points `x`, `y` and
`α d(x, y)² ≥ 4 π` it is not double geodesically `α`-strongly convex: the tangent vector of
norm `π` at the midpoint is not the logarithm of a point of the cap. -/
theorem cap_double_fails {c : Sphere V} {r : ℝ} {hr : r < π / 2} (x y : Sphere.Cap c r hr)
    (hxy : x ≠ y) {α : ℝ} (hα : 4 * π ≤ α * dist x y ^ 2) :
    GeodesicStronglyConvex dist (Set.univ : Set (Sphere.Cap c r hr)) α ∧
      ¬ DoubleGeodesicStronglyConvex dist (Set.univ : Set (Sphere.Cap c r hr)) α := by
  refine ⟨fun _ _ _ _ _ _ _ _ => trivial, fun h => ?_⟩
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set m := geodesic x y (1 / 2)
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hmx : logMap m x ≠ 0 := by
    rw [Ne, logMap_eq_zero_iff]
    intro h0
    have h2 : dist x m = 1 / 2 * dist x y := dist_left_geodesic x y ht
    rw [← h0, dist_self] at h2
    linarith
  have hn : 0 < ‖logMap m x‖ := norm_pos_iff.mpr hmx
  set z := (π / ‖logMap m x‖) • logMap m x
  have hz : ‖z‖ = π := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  obtain ⟨w, -, hw⟩ := h x trivial y trivial (1 / 2) ht z (by rw [hz]; nlinarith)
  have h1 : dist m w < π := by
    rw [Sphere.Cap.dist_eq]; exact Sphere.Cap.short m w
  rw [← norm_logMap, hw, hz] at h1
  exact lt_irrefl _ h1

/-- **The residual does not vanish on the sphere.** For a tangent vector `w` at `x` of norm
`2 π`, `exp_x 0 = x`, the transport from `x` to `x` fixes `w`, `exp_x w = x` and `log_x x = 0`.
So the residual of the exponential map operator at `(0, w)` is `-w ≠ 0`, while
`C max(‖0‖² ‖w‖, ‖w‖² ‖0‖) = 0`: the growth condition of Theorem 7.2 fails for every `C`. -/
theorem sphere_residual (x : Sphere V) (w : x.tangent) (hw : ‖w‖ = 2 * π) :
    x.expPt 0 = x ∧ (∀ h : dist x x < π, Sphere.parallel h w = w) ∧ x.expPt w = x ∧
      x.logVec x = 0 := by
  refine ⟨Sphere.expPt_zero x, fun h => Sphere.parallel_self h w, ?_, Sphere.logVec_self x⟩
  apply Sphere.ext
  change Real.cos ‖w‖ • x.vec + Real.sinc ‖w‖ • (w : V) = x.vec
  rw [hw, Real.cos_two_pi, Real.sinc_of_ne_zero (by positivity), Real.sin_two_pi, zero_div,
    zero_smul, add_zero, one_smul]

/-- The great circle in a unit direction: `exp_x(α p) = cos α · x + sin α · p` for `α ≥ 0`. -/
theorem expPt_unit (x : Sphere V) (p : x.tangent) (hp : ‖p‖ = 1) {α : ℝ} (hα : 0 ≤ α) :
    (x.expPt (α • p)).vec = Real.cos α • x.vec + Real.sin α • (p : V) := by
  change Real.cos ‖α • p‖ • x.vec + Real.sinc ‖α • p‖ • ((α • p : x.tangent) : V) = _
  rw [norm_smul, hp, mul_one, Real.norm_of_nonneg hα, Submodule.coe_smul, smul_smul,
    Sphere.sinc_times]

/-- The identity behind the half-angle substitution: with `τ = tan(α/2)` and `|α| < π`,
`a cos α + b sin α - c = -cos²(α/2) ((a + c) τ² - 2 b τ + (c - a))`. -/
theorem half_angle (a b c α : ℝ) (hα : |α| < π) :
    a * Real.cos α + b * Real.sin α - c =
      -(Real.cos (α / 2) ^ 2 * ((a + c) * Real.tan (α / 2) ^ 2 - 2 * b * Real.tan (α / 2) +
        (c - a))) := by
  have hc : Real.cos (α / 2) ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo ⟨_, _⟩).ne' <;> [skip; skip] <;>
      cases abs_lt.mp hα <;> linarith
  set h := α / 2 with hh
  have hα2 : α = 2 * h := by rw [hh]; ring
  rw [Real.tan_eq_sin_div_cos, hα2, Real.cos_two_mul, Real.sin_two_mul]
  have e : Real.cos h ^ 2 * ((a + c) * (Real.sin h / Real.cos h) ^ 2 -
      2 * b * (Real.sin h / Real.cos h) + (c - a)) =
      (a + c) * Real.sin h ^ 2 - 2 * b * Real.sin h * Real.cos h + (c - a) * Real.cos h ^ 2 := by
    field_simp
  rw [e]
  linear_combination (a + c) * Real.sin_sq_add_cos_sq h

/-- **The printed exit time is wrong** (Proposition 9.3). At the center `x₀` of the cap of radius
`π/3` and for every unit tangent vector `p`, the printed formula gives `π/2`. But the great
circle in the direction `p` reaches the distance `π/3` from `x₀` at time `π/3`, and at time `π/2`
it is at distance `π/2`, outside the cap. -/
theorem printed_exit_fails (x₀ : Sphere V) (p : x₀.tangent) (hp : ‖p‖ = 1) :
    printedExitTime x₀ x₀ p (π / 3) = π / 2 ∧ dist (x₀.expPt ((π / 2) • p)) x₀ = π / 2 ∧
      dist (x₀.expPt ((π / 3) • p)) x₀ = π / 3 := by
  have hb : ⟪x₀.vec, (p : V)⟫ = 0 := Sphere.normal x₀ p
  have ha : ⟪x₀.vec, x₀.vec⟫ = 1 := Sphere.self x₀
  have hd (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ π) : dist (x₀.expPt (α • p)) x₀ = α := by
    rw [dist_comm, Sphere.dist_expPt x₀ _ (by rw [norm_smul, hp, mul_one, Real.norm_of_nonneg h0]; exact h1),
      norm_smul, hp, mul_one, Real.norm_of_nonneg h0]
  refine ⟨?_, hd _ (by positivity) (by linarith [pi_pos]), hd _ (by positivity) (by linarith [pi_pos])⟩
  have hs : Real.sin (π / 3 / 2) = 1 / 2 := by
    rw [show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]
  rw [printedExitTime, hb, ha, hs]
  norm_num [Real.arctan_one]
  ring

section Quadratic

variable {a b c sq : ℝ}

/-- The quadratic `(a + c) τ² - 2 b τ + (c - a)` times `a + c` factors through its roots. -/
theorem quad_factor (hsq2 : sq ^ 2 = a ^ 2 + b ^ 2 - c ^ 2) (τ : ℝ) :
    (a + c) * ((a + c) * τ ^ 2 - 2 * b * τ + (c - a)) =
      ((a + c) * τ - (b + sq)) * ((a + c) * τ - (b - sq)) := by
  linear_combination hsq2

theorem quad_nonpos (hpos : 0 < a + c) (hsq2 : sq ^ 2 = a ^ 2 + b ^ 2 - c ^ 2)
    (hbs : |b| ≤ sq) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ (b + sq) / (a + c)) :
    (a + c) * τ ^ 2 - 2 * b * τ + (c - a) ≤ 0 := by
  have f1 : (a + c) * τ - (b + sq) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  have f2 : 0 ≤ (a + c) * τ - (b - sq) := by
    have := mul_nonneg hpos.le h0
    linarith [le_abs_self b]
  have h := mul_nonpos_of_nonpos_of_nonneg f1 f2
  rw [← quad_factor hsq2] at h
  exact nonpos_of_mul_nonpos_right h hpos

theorem quad_pos (hpos : 0 < a + c) (hsq2 : sq ^ 2 = a ^ 2 + b ^ 2 - c ^ 2)
    (hbs : |b| ≤ sq) {τ : ℝ} (h1 : (b + sq) / (a + c) < τ) :
    0 < (a + c) * τ ^ 2 - 2 * b * τ + (c - a) := by
  have f1 : 0 < (a + c) * τ - (b + sq) := by
    have := mul_lt_mul_of_pos_left h1 hpos
    rw [mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  have f2 : 0 < (a + c) * τ - (b - sq) := by
    have hs0 : 0 ≤ sq := (abs_nonneg b).trans hbs
    linarith [le_abs_self b, neg_abs_le b]
  have h := mul_pos f1 f2
  rw [← quad_factor hsq2] at h
  exact pos_of_mul_pos_right h hpos.le

theorem quad_root (hpos : 0 < a + c) (hsq2 : sq ^ 2 = a ^ 2 + b ^ 2 - c ^ 2) :
    (a + c) * ((b + sq) / (a + c)) ^ 2 - 2 * b * ((b + sq) / (a + c)) + (c - a) = 0 := by
  have h := quad_factor hsq2 ((b + sq) / (a + c))
  rw [mul_div_cancel₀ _ hpos.ne', sub_self, zero_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact h

end Quadratic

/-- The cosine of the distance from `x₀` along the great circle: `a cos α + b sin α`. -/
theorem inner_expPt_unit (x x₀ : Sphere V) (p : x.tangent) (hp : ‖p‖ = 1) {α : ℝ}
    (hα : 0 ≤ α) :
    ⟪(x.expPt (α • p)).vec, x₀.vec⟫ =
      ⟪x₀.vec, x.vec⟫ * Real.cos α + ⟪x₀.vec, (p : V)⟫ * Real.sin α := by
  rw [expPt_unit x p hp hα, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm x.vec, real_inner_comm (p : V)]
  ring

/-- **The exit time from a cap** (Proposition 9.3, corrected). Let `x` lie in the cap of radius
`r < π/2` around `x₀` and let `p` be a unit tangent vector at `x`. Then the exit time `α*` lies in
`[0, π)`, the point `exp_x(α* p)` is at distance exactly `r` from `x₀`, the points `exp_x(α p)`
with `0 ≤ α ≤ α*` lie in the cap, and those with `α* < α < π` do not. -/
theorem exit_time (x x₀ : Sphere V) (p : x.tangent) (hp : ‖p‖ = 1) {r : ℝ} (hr : r < π / 2)
    (hx : dist x x₀ ≤ r) :
    0 ≤ exitTime x x₀ p r ∧ exitTime x x₀ p r < π ∧
      dist (x.expPt (exitTime x x₀ p r • p)) x₀ = r ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (exitTime x x₀ p r), dist (x.expPt (α • p)) x₀ ≤ r) ∧
      ∀ α ∈ Set.Ioo (exitTime x x₀ p r) π, r < dist (x.expPt (α • p)) x₀ := by
  have hr0 : 0 ≤ r := dist_nonneg.trans hx
  have hrπ : r ≤ π := by linarith [pi_pos]
  have hrm : r ∈ Set.Icc 0 π := ⟨hr0, hrπ⟩
  set a := ⟪x₀.vec, x.vec⟫ with ha
  set b := ⟪x₀.vec, (p : V)⟫ with hb
  set c := Real.cos r with hc
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hr⟩
  have hac : c ≤ a := by
    rw [ha, real_inner_comm, ← Sphere.cos_dist, hc]
    exact Real.strictAntiOn_cos.antitoneOn ⟨dist_nonneg, (hx.trans hr.le).trans (by linarith [pi_pos])⟩
      hrm hx
  have hΔ : b ^ 2 ≤ a ^ 2 + b ^ 2 - c ^ 2 := by nlinarith
  set sq := √(a ^ 2 + b ^ 2 - c ^ 2) with hsq
  have hsq2 : sq ^ 2 = a ^ 2 + b ^ 2 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hbs : |b| ≤ sq := Real.abs_le_sqrt hΔ
  have hpos : 0 < a + c := by linarith
  set tp := (b + sq) / (a + c) with htp
  have htp0 : 0 ≤ tp := div_nonneg (by linarith [neg_abs_le b]) hpos.le
  set θ := Real.arctan tp with hθ
  have hθ0 : 0 ≤ θ := Real.arctan_nonneg.mpr htp0
  have hθ1 : θ < π / 2 := Real.arctan_lt_pi_div_two tp
  have hexit : exitTime x x₀ p r = 2 * θ := rfl
  have hg : ∀ α : ℝ, 0 ≤ α → ⟪(x.expPt (α • p)).vec, x₀.vec⟫ = a * Real.cos α + b * Real.sin α :=
    fun α hα => inner_expPt_unit x x₀ p hp hα
  rw [hexit]
  refine ⟨by linarith, by linarith, ?_, fun α hα => ?_, fun α hα => ?_⟩
  · apply Sphere.dist_of_cos hr0 hrπ
    have h1 := half_angle a b c (2 * θ) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hq : (a + c) * tp ^ 2 - 2 * b * tp + (c - a) = 0 := quad_root hpos hsq2
    have ht : Real.tan θ = tp := Real.tan_arctan tp
    rw [show 2 * θ / 2 = θ by ring, ht, hq, mul_zero, neg_zero] at h1
    rw [hg _ (by linarith)]
    linarith
  · have hα0 : 0 ≤ α := hα.1
    have hτ0 : 0 ≤ Real.tan (α / 2) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith [hα.2])
    have hτ1 : Real.tan (α / 2) ≤ tp := by
      rw [← Real.arctan_le_arctan_iff, Real.arctan_tan (by linarith) (by linarith [hα.2]), ← hθ]
      linarith [hα.2]
    have hQ := quad_nonpos hpos hsq2 hbs hτ0 hτ1
    have h1 := half_angle a b c α (by rw [abs_of_nonneg hα0]; linarith [hα.2])
    have h2 := mul_nonneg (sq_nonneg (Real.cos (α / 2))) (neg_nonneg.mpr hQ)
    have hle : c ≤ ⟪(x.expPt (α • p)).vec, x₀.vec⟫ := by rw [hg α hα0]; linarith
    rw [← Sphere.cos_dist] at hle
    by_contra hgt
    rw [not_le] at hgt
    have hmem : dist (x.expPt (α • p)) x₀ ∈ Set.Icc 0 π :=
      ⟨dist_nonneg, Sphere.dist_le_pi (x.expPt (α • p)) x₀⟩
    have := Real.strictAntiOn_cos hrm hmem hgt
    linarith
  · have hα0 : 0 ≤ α := by linarith [hα.1]
    have hτ1 : tp < Real.tan (α / 2) := by
      rw [← Real.arctan_lt_arctan_iff, Real.arctan_tan (by linarith) (by linarith [hα.2]), ← hθ]
      linarith [hα.1]
    have hQ := quad_pos hpos hsq2 hbs hτ1
    have hcos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hα.2]⟩
    have h1 := half_angle a b c α (by rw [abs_of_nonneg hα0]; exact hα.2)
    have h2 := mul_pos (pow_pos hcos 2) hQ
    have hlt : ⟪(x.expPt (α • p)).vec, x₀.vec⟫ < c := by rw [hg α hα0]; linarith
    rw [← Sphere.cos_dist] at hlt
    by_contra hle
    rw [not_lt] at hle
    have hmem : dist (x.expPt (α • p)) x₀ ∈ Set.Icc 0 π :=
      ⟨dist_nonneg, Sphere.dist_le_pi (x.expPt (α • p)) x₀⟩
    have := Real.strictAntiOn_cos.antitoneOn hmem hrm hle
    linarith

/-- The last step of the reduction: a point `exp_x ℓ'` of the cap with `ℓ'` in the plane and an
objective value at most that of `z` gives a unit direction in the plane whose exit point is at
least as good. -/
theorem lmo_final (x x₀ : Sphere V) {r : ℝ} (hr : r < π / 2) (hx : dist x x₀ ≤ r) (v : x.tangent)
    (hv : v ≠ 0) (P : Submodule ℝ V) (hvP : (v : V) ∈ P) (ℓ' : x.tangent) (hℓ' : ‖ℓ'‖ < π)
    (hℓP : (ℓ' : V) ∈ P) (hin : dist (x.expPt ℓ') x₀ ≤ r) {m : ℝ}
    (hm : ⟪(v : V), (ℓ' : V)⟫ ≤ m) :
    ∃ p : x.tangent, ‖p‖ = 1 ∧ (p : V) ∈ P ∧ exitTime x x₀ p r * ⟪(v : V), (p : V)⟫ ≤ m := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rcases lt_or_ge ⟪(v : V), (ℓ' : V)⟫ 0 with hneg | hnn
  · have hρ : 0 < ‖ℓ'‖ := by
      rcases (norm_nonneg ℓ').lt_or_eq with h | h
      · exact h
      · rw [eq_comm, norm_eq_zero] at h
        rw [h, Submodule.coe_zero, inner_zero_right] at hneg
        exact absurd hneg (lt_irrefl 0)
    set p : x.tangent := (1 / ‖ℓ'‖) • ℓ' with hp
    have hpn : ‖p‖ = 1 := by
      rw [hp, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hρ.ne']
    refine ⟨p, hpn, P.smul_mem _ hℓP, ?_⟩
    obtain ⟨h0, hπ, -, -, hout⟩ := exit_time x x₀ p hpn hr hx
    have hlp : ‖ℓ'‖ • p = ℓ' := by rw [hp, smul_smul, mul_one_div_cancel hρ.ne', one_smul]
    have hge : ‖ℓ'‖ ≤ exitTime x x₀ p r := by
      by_contra hlt
      rw [not_le] at hlt
      have := hout ‖ℓ'‖ ⟨hlt, hℓ'⟩
      rw [hlp] at this
      linarith
    have hvp : ⟪(v : V), (p : V)⟫ < 0 := by
      rw [hp, Submodule.coe_smul, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (by positivity) hneg
    have e : ‖ℓ'‖ * ⟪(v : V), (p : V)⟫ = ⟪(v : V), (ℓ' : V)⟫ := by
      rw [← real_inner_smul_right, ← Submodule.coe_smul, hlp]
    nlinarith
  · set p : x.tangent := -((1 / ‖v‖) • v) with hp
    have hpn : ‖p‖ = 1 := by
      rw [hp, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hvn.ne']
    refine ⟨p, hpn, P.neg_mem (P.smul_mem _ hvP), ?_⟩
    obtain ⟨h0, -⟩ := exit_time x x₀ p hpn hr hx
    have hvp : ⟪(v : V), (p : V)⟫ = -‖v‖ := by
      rw [hp, Submodule.coe_neg, Submodule.coe_smul, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, Submodule.norm_coe]
      field_simp
    rw [hvp]
    nlinarith

/-- The cosine of the distance from `x₀` to `exp_x ℓ`, for `d(x, x₀) < π`, is
`cos ‖ℓ‖ cos d(x, x₀) + sinc ‖ℓ‖ sinc d(x, x₀) ⟪ℓ, log_x x₀⟫`. -/
theorem inner_expPt_center (x x₀ : Sphere V) (hd : dist x x₀ < π) (ℓ : x.tangent) :
    ⟪(x.expPt ℓ).vec, x₀.vec⟫ = Real.cos ‖ℓ‖ * Real.cos (dist x x₀) +
      Real.sinc ‖ℓ‖ * Real.sinc (dist x x₀) * ⟪(ℓ : V), (x.logVec x₀ : V)⟫ := by
  have e := congrArg Sphere.vec (Sphere.expPt_logVec hd)
  simp only [Sphere.expPt, Sphere.norm_logVec hd] at e
  change ⟪Real.cos ‖ℓ‖ • x.vec + Real.sinc ‖ℓ‖ • (ℓ : V), x₀.vec⟫ = _
  rw [← e]
  have h1 : ⟪x.vec, (x.logVec x₀ : V)⟫ = 0 := Sphere.normal x _
  have h2 : ⟪(ℓ : V), x.vec⟫ = 0 := by rw [real_inner_comm]; exact Sphere.normal x ℓ
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2,
    Sphere.self]
  ring

/-- **The linear minimization oracle over a cap reduces to a plane** (Theorem 9.1 and
Proposition 9.2 on the sphere). Let `x` lie in the cap of radius `r < π/2` around `x₀` and let
`v ≠ 0` be a tangent vector at `x`, not a multiple of `log_x x₀` unless `x = x₀`. For every point
`z` of the cap there is a unit vector `p` in the span of `log_x x₀` and `v` whose exit point
`exp_x(α*(p) p)`, which lies on the boundary of the cap, satisfies
`⟪v, α*(p) p⟫ ≤ ⟪v, log_x z⟫`. -/
theorem lmo_plane (x x₀ : Sphere V) {r : ℝ} (hr : r < π / 2) (hx : dist x x₀ ≤ r) (v : x.tangent)
    (hv : v ≠ 0) (hnd : x = x₀ ∨ ∀ c : ℝ, (v : V) ≠ c • (x.logVec x₀ : V)) (z : Sphere V)
    (hz : dist z x₀ ≤ r) :
    ∃ p : x.tangent, ‖p‖ = 1 ∧
      (p : V) ∈ Submodule.span ℝ {(x.logVec x₀ : V), (v : V)} ∧
      exitTime x x₀ p r * ⟪(v : V), (p : V)⟫ ≤ ⟪(v : V), (x.logVec z : V)⟫ := by
  set P := Submodule.span ℝ {(x.logVec x₀ : V), (v : V)} with hP
  have hvP : (v : V) ∈ P := Submodule.subset_span (by simp)
  have heP : (x.logVec x₀ : V) ∈ P := Submodule.subset_span (by simp)
  have hxz : dist x z < π := by
    linarith [dist_triangle x x₀ z, dist_comm x₀ z, pi_pos]
  have hx0 : dist x x₀ < π := by linarith [pi_pos]
  set ℓ := x.logVec z with hℓ
  have hℓn : ‖ℓ‖ = dist x z := Sphere.norm_logVec hxz
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hcs : -(‖v‖ * ‖ℓ‖) ≤ ⟪(v : V), (ℓ : V)⟫ := by
    have := neg_abs_le ⟪(v : V), (ℓ : V)⟫
    have h2 := abs_real_inner_le_norm (v : V) (ℓ : V)
    rw [Submodule.norm_coe, Submodule.norm_coe] at h2
    linarith
  by_cases hxx : x = x₀
  · -- at the center
    subst hxx
    set ℓ' : x.tangent := -((‖ℓ‖ / ‖v‖) • v) with hℓ'
    have hℓ'n : ‖ℓ'‖ = ‖ℓ‖ := by
      rw [hℓ', norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
    refine lmo_final x x hr hx v hv P hvP ℓ' (by rw [hℓ'n, hℓn]; exact hxz)
      (P.neg_mem (P.smul_mem _ hvP)) ?_ ?_
    · rw [dist_comm, Sphere.dist_expPt x ℓ' (by rw [hℓ'n, hℓn]; exact hxz.le), hℓ'n, hℓn,
        dist_comm]
      exact hz
    · rw [hℓ', Submodule.coe_neg, Submodule.coe_smul, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, Submodule.norm_coe]
      have e : ‖ℓ‖ / ‖v‖ * ‖v‖ ^ 2 = ‖v‖ * ‖ℓ‖ := by field_simp
      rw [e]
      exact hcs
  · -- the generic case
    have hnd' : ∀ c : ℝ, (v : V) ≠ c • (x.logVec x₀ : V) := hnd.resolve_left hxx
    obtain ⟨e, he⟩ : ∃ e : x.tangent, e = x.logVec x₀ := ⟨_, rfl⟩
    rw [← he] at hnd' heP
    have hd0 : 0 < dist x x₀ := dist_pos.mpr hxx
    have hen : ‖e‖ = dist x x₀ := by rw [he]; exact Sphere.norm_logVec hx0
    have hen0 : 0 < ‖e‖ := hen ▸ hd0
    obtain ⟨ê, hê⟩ : ∃ ê : x.tangent, ê = (1 / ‖e‖) • e := ⟨_, rfl⟩
    have hêV : (ê : V) = (1 / ‖e‖) • (e : V) := by rw [hê, Submodule.coe_smul]
    have hêê : ⟪(ê : V), (ê : V)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, hê, norm_smul,
        Real.norm_of_nonneg (by positivity), one_div_mul_cancel hen0.ne', one_pow]
    have heê : (e : V) = ‖e‖ • (ê : V) := by
      rw [hêV, smul_smul, mul_one_div_cancel hen0.ne', one_smul]
    have hê1 : ‖(ê : V)‖ = 1 := by
      have := hêê; rw [real_inner_self_eq_norm_sq] at this
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
        (this.trans (one_pow 2).symm)
    obtain ⟨u, hu⟩ : ∃ u : x.tangent, u = v - ⟪(v : V), (ê : V)⟫ • ê := ⟨_, rfl⟩
    have huV : (u : V) = (v : V) - ⟪(v : V), (ê : V)⟫ • (ê : V) := by
      rw [hu, Submodule.coe_sub, Submodule.coe_smul]
    have hu0 : u ≠ 0 := by
      intro h
      apply hnd' (⟪(v : V), (ê : V)⟫ / ‖e‖)
      have h1 : (v : V) = ⟪(v : V), (ê : V)⟫ • (ê : V) := by
        rw [← sub_eq_zero, ← huV, h, Submodule.coe_zero]
      calc (v : V) = ⟪(v : V), (ê : V)⟫ • (ê : V) := h1
        _ = ⟪(v : V), (ê : V)⟫ • ((1 / ‖e‖) • (e : V)) := by rw [hêV]
        _ = (⟪(v : V), (ê : V)⟫ / ‖e‖) • (e : V) := by rw [smul_smul]; ring_nf
    have hun0 : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    obtain ⟨n, hn⟩ : ∃ n : x.tangent, n = (1 / ‖u‖) • u := ⟨_, rfl⟩
    have hnV : (n : V) = (1 / ‖u‖) • (u : V) := by rw [hn, Submodule.coe_smul]
    have hnn : ⟪(n : V), (n : V)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, hn, norm_smul,
        Real.norm_of_nonneg (by positivity), one_div_mul_cancel hun0.ne', one_pow]
    have hn1 : ‖(n : V)‖ = 1 := by
      have := hnn; rw [real_inner_self_eq_norm_sq] at this
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
        (this.trans (one_pow 2).symm)
    have hun : (u : V) = ‖u‖ • (n : V) := by
      rw [hnV, smul_smul, mul_one_div_cancel hun0.ne', one_smul]
    have hên : ⟪(ê : V), (n : V)⟫ = 0 := by
      have h1 : ⟪(ê : V), (u : V)⟫ = 0 := by
        rw [huV, inner_sub_right, real_inner_smul_right, hêê, real_inner_comm]
        ring
      rw [hun, real_inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left hun0.ne'
    have hnê : ⟪(n : V), (ê : V)⟫ = 0 := by rw [real_inner_comm]; exact hên
    have hv' : (v : V) = ⟪(v : V), (ê : V)⟫ • (ê : V) + ‖u‖ • (n : V) := by
      rw [← hun, huV]; abel
    obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = ⟪(ℓ : V), (ê : V)⟫ := ⟨_, rfl⟩
    have hα₁ρ : α₁ ^ 2 ≤ ‖ℓ‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (ℓ : V) (ê : V)
      rw [hê1, mul_one, Submodule.norm_coe, ← hα₁] at h1
      rw [← sq_abs α₁]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = √(‖ℓ‖ ^ 2 - α₁ ^ 2) := ⟨_, rfl⟩
    have hβ0 : 0 ≤ β := hβ ▸ Real.sqrt_nonneg _
    have hβ2 : β ^ 2 = ‖ℓ‖ ^ 2 - α₁ ^ 2 := by rw [hβ]; exact Real.sq_sqrt (by linarith)
    obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : x.tangent, ℓ' = α₁ • ê - β • n := ⟨_, rfl⟩
    have hℓ'V : (ℓ' : V) = α₁ • (ê : V) - β • (n : V) := by
      rw [hℓ', Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul]
    have hℓ'ê : ⟪(ℓ' : V), (ê : V)⟫ = α₁ := by
      rw [hℓ'V, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hêê, hnê]
      ring
    have hℓ'n' : ⟪(n : V), (ℓ' : V)⟫ = -β := by
      rw [hℓ'V, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hnn, hnê]
      ring
    have hℓ'n : ‖ℓ'‖ = ‖ℓ‖ := by
      have h1 : ‖(ℓ' : V)‖ ^ 2 = ‖ℓ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hℓ'V, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          hêê, hnn, hên, hnê]
        linarith
      rw [Submodule.norm_coe] at h1
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
    have hℓ'e : ⟪(ℓ' : V), (e : V)⟫ = ⟪(ℓ : V), (e : V)⟫ := by
      rw [heê, real_inner_smul_right, real_inner_smul_right, hℓ'ê, ← hα₁]
    -- the objective does not increase
    have hobj : ⟪(v : V), (ℓ' : V)⟫ ≤ ⟪(v : V), (ℓ : V)⟫ := by
      have hnℓ : -β ≤ ⟪(n : V), (ℓ : V)⟫ := by
        have e1 : ⟪(n : V), (ℓ : V)⟫ = ⟪(n : V), (ℓ : V) - α₁ • (ê : V)⟫ := by
          rw [inner_sub_right, real_inner_smul_right, hnê, mul_zero, sub_zero]
        have e2 : ‖(ℓ : V) - α₁ • (ê : V)‖ ^ 2 = β ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right, ← hα₁, Submodule.norm_coe, hβ2, hê1]
          ring
        have e3 : ‖(ℓ : V) - α₁ • (ê : V)‖ = β :=
          (pow_left_inj₀ (norm_nonneg _) hβ0 two_ne_zero).mp e2
        have h3 := neg_abs_le ⟪(n : V), (ℓ : V) - α₁ • (ê : V)⟫
        have h4 := abs_real_inner_le_norm (n : V) ((ℓ : V) - α₁ • (ê : V))
        rw [hn1, one_mul, e3] at h4
        linarith
      have hêℓ' : ⟪(ê : V), (ℓ' : V)⟫ = α₁ := by rw [real_inner_comm]; exact hℓ'ê
      have hêℓ : ⟪(ê : V), (ℓ : V)⟫ = α₁ := by rw [real_inner_comm, hα₁]
      have e4 : ⟪(v : V), (ℓ' : V)⟫ = ⟪(v : V), (ê : V)⟫ * α₁ - ‖u‖ * β := by
        conv_lhs => rw [hv']
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hêℓ', hℓ'n']
        ring
      have e5 : ⟪(v : V), (ℓ : V)⟫ = ⟪(v : V), (ê : V)⟫ * α₁ + ‖u‖ * ⟪(n : V), (ℓ : V)⟫ := by
        conv_lhs => rw [hv']
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hêℓ]
      rw [e4, e5]
      nlinarith [mul_le_mul_of_nonneg_left hnℓ hun0.le]
    -- the plane
    have hspan : (ℓ' : V) ∈ P := by
      have hê' : (ê : V) ∈ P := by rw [hêV]; exact P.smul_mem _ heP
      have hn' : (n : V) ∈ P := by
        rw [hnV, huV]
        exact P.smul_mem _ (P.sub_mem hvP (P.smul_mem _ hê'))
      rw [hℓ'V]
      exact P.sub_mem (P.smul_mem _ hê') (P.smul_mem _ hn')
    -- the distance to the center
    have hdist : dist (x.expPt ℓ') x₀ ≤ r := by
      have h1 := inner_expPt_center x x₀ hx0 ℓ'
      have h2 := inner_expPt_center x x₀ hx0 ℓ
      rw [← he, hℓ'n, hℓ'e] at h1
      rw [← he, hℓ, Sphere.expPt_logVec hxz] at h2
      have h3 : dist (x.expPt ℓ') x₀ = dist z x₀ :=
        Sphere.dist_of_cos dist_nonneg (Sphere.dist_le_pi _ _)
          (by rw [h1, ← h2, Sphere.cos_dist])
      rw [h3]; exact hz
    exact lmo_final x x₀ hr hx v hv P hvP ℓ' (by rw [hℓ'n, hℓn]; exact hxz) hspan hdist hobj

end Lemmata.RiemannianStronglyConvexSets
