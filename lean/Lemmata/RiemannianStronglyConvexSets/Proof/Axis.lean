module

public import Lemmata.RiemannianStronglyConvexSets.Proof.Sphere

@[expose] public section

/-!
# Theorem 9.1 in all cases on the sphere

When `v` is a multiple of `log_x x₀` the plane of Theorem 9.1 degenerates to a line. The
minimum over the cap is then attained at one of the two points where the line through `x` and
`x₀` leaves the cap: the component of `log_x z` along `-log_x x₀` is at most `r - d(x, x₀)` for
every `z` in the cap.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian Lemmata.ConstantCurvature Real
open scoped RealInnerProductSpace

section SphereAxis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A trigonometric inequality: for `0 ≤ u ≤ s < π`, `d ≥ 0` and `d + u ≤ π/2`,
`cos s cos d - (u / s) sin s sin d ≤ cos (d + u)`. -/
theorem cos_combo_le {d u s : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hdu : d + u ≤ π / 2) (hus : u ≤ s)
    (hs : s < π) (hs0 : 0 < s) :
    Real.cos s * Real.cos d - u / s * Real.sin s * Real.sin d ≤ Real.cos (d + u) := by
  rw [Real.cos_add]
  have hA : Real.cos s ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu hs.le hus
  have hcd : Real.sin u ≤ Real.cos d := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have hsd : Real.sin d ≤ Real.cos u := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have hsd0 : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos])
  have hcd0 : 0 ≤ Real.cos d :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hss : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 hs
  set B := Real.sin u - u / s * Real.sin s with hB
  have key : Real.sin d * B ≤ Real.cos d * (Real.cos u - Real.cos s) := by
    rcases le_or_gt B 0 with hB0 | hB0
    · nlinarith [mul_nonneg hcd0 (sub_nonneg.mpr hA)]
    · -- here `u > 0`
      have hu0 : 0 < u := by
        rcases hu.eq_or_lt with h | h
        · rw [← h, Real.sin_zero, zero_div, zero_mul, sub_zero] at hB
          linarith
        · exact h
      have hsu : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [pi_pos])
      have hx := xcot_anti hu hus hs
      rw [xcot_of_ne hu0.ne', xcot_of_ne hs0.ne', div_le_div_iff₀ hss hsu] at hx
      -- `s cos s sin u ≤ u cos u sin s`
      have h1 : Real.cos s * Real.sin u ≤ u / s * Real.cos u * Real.sin s := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hs0]
        nlinarith
      have h2 : Real.sin u * (Real.cos u - Real.cos s) ≥ Real.cos u * B := by
        rw [hB]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hcd (sub_nonneg.mpr hA),
        mul_le_mul_of_nonneg_right hsd hB0.le]
  nlinarith [key]

/-- **The component of a logarithm along the axis.** For `x`, `z` in the cap of radius
`r < π/2` around `x₀` with `x ≠ x₀`,
`⟪log_x z, log_x x₀⟫ ≥ -(r - d(x, x₀)) d(x, x₀)`. -/
theorem axis_component (x x₀ z : Sphere V) {r : ℝ} (hr : r < π / 2) (hx : dist x x₀ ≤ r)
    (hz : dist z x₀ ≤ r) (hxx : 0 < dist x x₀) :
    -((r - dist x x₀) * dist x x₀) ≤ ⟪(x.logVec z : V), (x.logVec x₀ : V)⟫ := by
  set d := dist x x₀ with hd
  set W := ⟪(x.logVec z : V), (x.logVec x₀ : V)⟫ with hW
  have hx0 : d < π := by linarith [pi_pos]
  have hxz : dist x z < π := by linarith [dist_triangle x x₀ z, dist_comm x₀ z, pi_pos]
  set s := dist x z with hs
  by_contra hlt
  rw [not_le] at hlt
  -- `s > r - d`
  have hCS : |W| ≤ s * d := by
    have := abs_real_inner_le_norm (x.logVec z : V) (x.logVec x₀ : V)
    rwa [Submodule.norm_coe, Submodule.norm_coe, Sphere.norm_logVec hxz,
      Sphere.norm_logVec hx0] at this
  have hsu : r - d < s := by
    have h1 : (r - d) * d < s * d := by
      have := neg_abs_le W
      linarith
    exact lt_of_mul_lt_mul_right h1 (by linarith)
  have hs0 : 0 < s := by linarith
  -- the law of cosines at `x`
  have hlaw := inner_expPt_center x x₀ hx0 (x.logVec z)
  rw [Sphere.expPt_logVec hxz, Sphere.norm_logVec hxz] at hlaw
  have hsinc_s : 0 < Real.sinc s := Sphere.sinc_pos hs0.le hxz
  have hsinc_d : 0 < Real.sinc d := Sphere.sinc_pos hxx.le hx0
  have hsd : Real.sinc s * Real.sinc d * W < Real.sinc s * Real.sinc d * (-((r - d) * d)) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have e1 : Real.sinc s * Real.sinc d * (-((r - d) * d)) =
      -((r - d) / s * Real.sin s * Real.sin d) := by
    rw [← Sphere.sinc_times s, ← Sphere.sinc_times d]
    field_simp
  have hcombo := cos_combo_le hxx.le (by linarith) (by linarith) hsu.le hxz hs0
  rw [show d + (r - d) = r by ring] at hcombo
  have hin : Real.cos r ≤ ⟪z.vec, x₀.vec⟫ := by
    rw [← Sphere.cos_dist]
    exact Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg (by linarith [pi_pos]) hz
  rw [hlaw] at hin
  linarith

/-- The point at signed distance `t` from `x` towards `x₀` on the great circle through `x` and
`x₀`: the cosine of its distance from `x₀` is `cos (d(x, x₀) - t)`. -/
theorem inner_axis (x x₀ : Sphere V) (hx0 : 0 < dist x x₀) (hxπ : dist x x₀ < π) (t : ℝ) :
    ⟪(x.expPt ((t / dist x x₀) • x.logVec x₀)).vec, x₀.vec⟫ = Real.cos (dist x x₀ - t) := by
  have hn : ‖(t / dist x x₀) • x.logVec x₀‖ = |t| := by
    rw [norm_smul, Sphere.norm_logVec hxπ, Real.norm_eq_abs, abs_div, abs_of_pos hx0,
      div_mul_cancel₀ _ hx0.ne']
  rw [inner_expPt_center x x₀ hxπ, hn, Submodule.coe_smul, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Submodule.norm_coe, Sphere.norm_logVec hxπ, Real.cos_abs,
    Real.cos_sub]
  have hsd : Real.sinc (dist x x₀) * dist x x₀ = Real.sin (dist x x₀) := Sphere.sinc_times _
  have hst : Real.sinc |t| * t = Real.sin t := by
    rcases le_or_gt 0 t with htp | htn
    · rw [abs_of_nonneg htp]; exact Sphere.sinc_times t
    · rw [abs_of_neg htn]
      have := Sphere.sinc_times (-t)
      rw [Real.sin_neg] at this
      linarith
  have e : Real.sinc |t| * Real.sinc (dist x x₀) * (t / dist x x₀ * dist x x₀ ^ 2) =
      (Real.sinc |t| * t) * (Real.sinc (dist x x₀) * dist x x₀) := by
    field_simp
  rw [e, hst, hsd]
  ring

/-- **Theorem 9.1 on the sphere, the degenerate case.** If `x ≠ x₀` lies in the cap of radius
`r < π/2` around `x₀` and `v ≠ 0` is a multiple of `log_x x₀`, then for every point `z` of the
cap there is a unit vector `p` on the line spanned by `log_x x₀` with
`α*(p) ⟪v, p⟫ ≤ ⟪v, log_x z⟫`. -/
theorem lmo_degenerate (x x₀ : Sphere V) {r : ℝ} (hr : r < π / 2) (hx : dist x x₀ ≤ r)
    (hxx : x ≠ x₀) (v : x.tangent) (hv : v ≠ 0) {c : ℝ} (hc : (v : V) = c • (x.logVec x₀ : V))
    (z : Sphere V) (hz : dist z x₀ ≤ r) :
    ∃ p : x.tangent, ‖p‖ = 1 ∧
      (p : V) ∈ Submodule.span ℝ {(x.logVec x₀ : V), (v : V)} ∧
      exitTime x x₀ p r * ⟪(v : V), (p : V)⟫ ≤ ⟪(v : V), (x.logVec z : V)⟫ := by
  set P := Submodule.span ℝ {(x.logVec x₀ : V), (v : V)} with hP
  have hvP : (v : V) ∈ P := Submodule.subset_span (by simp)
  have heP : (x.logVec x₀ : V) ∈ P := Submodule.subset_span (by simp)
  have hd0 : 0 < dist x x₀ := dist_pos.mpr hxx
  have hx0 : dist x x₀ < π := by linarith [pi_pos]
  have hxz : dist x z < π := by linarith [dist_triangle x x₀ z, dist_comm x₀ z, pi_pos]
  have hee : ⟪(x.logVec x₀ : V), (x.logVec x₀ : V)⟫ = dist x x₀ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, Sphere.norm_logVec hx0]
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hv
    apply Subtype.ext
    rw [hc, zero_smul]
    rfl
  -- the point at signed distance `t` towards `x₀`
  have haxis : ∀ t : ℝ, |t| < π → dist x x₀ - t ∈ Set.Icc (-r) r →
      ‖(t / dist x x₀) • x.logVec x₀‖ < π ∧
      ((t / dist x x₀) • x.logVec x₀ : x.tangent).1 ∈ P ∧
      dist (x.expPt ((t / dist x x₀) • x.logVec x₀)) x₀ ≤ r ∧
      ⟪(v : V), (((t / dist x x₀) • x.logVec x₀ : x.tangent) : V)⟫ = c * t * dist x x₀ := by
    intro t ht hmem
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [norm_smul, Sphere.norm_logVec hx0, Real.norm_eq_abs, abs_div, abs_of_pos hd0,
        div_mul_cancel₀ _ hd0.ne']
      exact ht
    · rw [Submodule.coe_smul]; exact P.smul_mem _ heP
    · have habs : |dist x x₀ - t| ≤ r := abs_le.mpr ⟨hmem.1, hmem.2⟩
      have hdist : dist (x.expPt ((t / dist x x₀) • x.logVec x₀)) x₀ = |dist x x₀ - t| :=
        Sphere.dist_of_cos (abs_nonneg _) (by linarith [pi_pos])
          (by rw [inner_axis x x₀ hd0 hx0 t, Real.cos_abs])
      rw [hdist]
      exact habs
    · rw [hc, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right, hee]
      field_simp
  have hzx : dist x z ≤ dist x x₀ + r := by
    linarith [dist_triangle x x₀ z, dist_comm x₀ z]
  rcases lt_or_gt_of_ne hc0 with hcn | hcp
  · -- `c < 0`: the boundary point beyond `x₀`
    have ht : |dist x x₀ + r| < π := by
      rw [abs_of_nonneg (by linarith [dist_nonneg (x := x) (y := x₀)])]
      linarith [pi_pos]
    have hm : dist x x₀ - (dist x x₀ + r) ∈ Set.Icc (-r) r :=
      ⟨by linarith, by linarith [dist_nonneg (x := x) (y := x₀)]⟩
    obtain ⟨h1, h2, h3, h4⟩ := haxis (dist x x₀ + r) ht hm
    refine lmo_final x x₀ hr hx v hv P hvP _ h1 h2 h3 ?_
    rw [h4, hc, real_inner_smul_left]
    have hCS : ⟪(x.logVec x₀ : V), (x.logVec z : V)⟫ ≤ dist x x₀ * (dist x x₀ + r) := by
      have := real_inner_le_norm (x.logVec x₀ : V) (x.logVec z : V)
      rw [Submodule.norm_coe, Submodule.norm_coe, Sphere.norm_logVec hx0,
        Sphere.norm_logVec hxz] at this
      exact this.trans (mul_le_mul_of_nonneg_left hzx hd0.le)
    nlinarith
  · -- `c > 0`: the boundary point behind `x`
    have ht : |(-(r - dist x x₀))| < π := by
      rw [abs_neg, abs_of_nonneg (by linarith)]
      linarith [pi_pos]
    have hm : dist x x₀ - -(r - dist x x₀) ∈ Set.Icc (-r) r :=
      ⟨by linarith [dist_nonneg (x := x) (y := x₀)], by linarith⟩
    obtain ⟨h1, h2, h3, h4⟩ := haxis (-(r - dist x x₀)) ht hm
    refine lmo_final x x₀ hr hx v hv P hvP _ h1 h2 h3 ?_
    rw [h4, hc, real_inner_smul_left]
    have hax := axis_component x x₀ z hr hx hz hd0
    rw [real_inner_comm] at hax
    nlinarith

/-- **Theorem 9.1 and Proposition 9.2 on the sphere, in all cases.** For `x` in the cap of
radius `r < π/2` around `x₀` and a tangent vector `v ≠ 0` at `x`, for every point `z` of the cap
there is a unit vector `p` in the span of `log_x x₀` and `v` with
`α*(p) ⟪v, p⟫ ≤ ⟪v, log_x z⟫`. -/
theorem lmo_cap (x x₀ : Sphere V) {r : ℝ} (hr : r < π / 2) (hx : dist x x₀ ≤ r) (v : x.tangent)
    (hv : v ≠ 0) (z : Sphere V) (hz : dist z x₀ ≤ r) :
    ∃ p : x.tangent, ‖p‖ = 1 ∧
      (p : V) ∈ Submodule.span ℝ {(x.logVec x₀ : V), (v : V)} ∧
      exitTime x x₀ p r * ⟪(v : V), (p : V)⟫ ≤ ⟪(v : V), (x.logVec z : V)⟫ := by
  by_cases hnd : x = x₀ ∨ ∀ c : ℝ, (v : V) ≠ c • (x.logVec x₀ : V)
  · exact lmo_plane x x₀ hr hx v hv hnd z hz
  · simp only [not_or, not_forall, not_not] at hnd
    obtain ⟨hxx, c, hc⟩ := hnd
    exact lmo_degenerate x x₀ hr hx hxx v hv hc z hz

end SphereAxis

end Lemmata.RiemannianStronglyConvexSets
