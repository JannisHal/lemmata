module

public import Lemmata.ConstantCurvature.Sphere.Comparison
public import Lemmata.ConstantCurvature.Proof.Scaled

@[expose] public section

/-!
# Caps of every positive curvature

The points of the geodesics of a cap in closed form, the geodesic convexity of the balls of
radius below `π / 2`, the comparison inequalities for every pair of bounds around `1`, and by
scaling the caps of every positive curvature and their products with hyperbolic spaces.
-/

namespace Lemmata.ConstantCurvature

open Real Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

namespace Sphere

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The points of a great-circle arc**: for `0 < d(x, y) < π` and every real `t`,
`exp_x (t log_x y) = (sin ((1 - t) d) / sin d) x + (sin (t d) / sin d) y`. -/
theorem expPt_smul_logVec {x y : Sphere V} (hd : 0 < dist x y) (hu : dist x y < π) (t : ℝ) :
    (x.expPt (t • x.logVec y)).vec =
      (sin ((1 - t) * dist x y) / sin (dist x y)) • x.vec +
        (sin (t * dist x y) / sin (dist x y)) • y.vec := by
  set d := dist x y with hd'
  have hs : 0 < sin d := sin_pos_of_pos_of_lt_pi hd hu
  have hn : ‖t • x.logVec y‖ = |t * d| := by
    rw [norm_smul, norm_logVec hu, Real.norm_eq_abs, abs_mul, abs_of_pos hd]
  have he : sinc |t * d| = sinc (t * d) := by
    rcases le_total 0 (t * d) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, sinc_neg]
  have hc : sinc (t * d) * t * (sinc d)⁻¹ = sin (t * d) / sin d := by
    rw [sinc_of_ne_zero hd.ne', inv_div]
    rcases eq_or_ne t 0 with ht | ht
    · simp [ht]
    rw [sinc_of_ne_zero (mul_ne_zero ht hd.ne')]
    field_simp
  have hx : sin ((1 - t) * d) / sin d = cos (t * d) - sin (t * d) / sin d * cos d := by
    rw [show (1 - t) * d = d - t * d by ring, sin_sub]
    field_simp
  change cos ‖t • x.logVec y‖ • x.vec + sinc ‖t • x.logVec y‖ •
    (t • ((sinc d)⁻¹ • (y.vec - cos d • x.vec))) = _
  rw [hn, cos_abs, he, smul_smul, smul_smul, hc, hx]
  module

namespace Cap

variable {c : Sphere V} {r : ℝ} {hr : r < π / 2}

/-- **The points of the geodesics of a cap**, in closed form: for `x ≠ y`, `t ∈ [0, 1]` and
`d = d(x, y)`, the point at `t` is `(sin ((1 - t) d) / sin d) x + (sin (t d) / sin d) y`. -/
theorem geodesic_vec (x y : Cap c r hr) (hd : 0 < dist x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (geodesic x y t).point.vec =
      (sin ((1 - t) * dist x y) / sin (dist x y)) • x.point.vec +
        (sin (t * dist x y) / sin (dist x y)) • y.point.vec := by
  rw [geodesic_point x y ht]
  exact expPt_smul_logVec hd (short x y) t

/-- **Balls of radius below `π / 2` are geodesically convex** in a cap: the geodesic between
two points within `ρ` of `p` stays within `ρ` of `p`. -/
theorem gConvexSet_ball (p : Cap c r hr) {ρ : ℝ} (hρ : ρ < π / 2) :
    GConvexSet {x : Cap c r hr | dist x p ≤ ρ} := by
  intro x hx y hy t ht
  change dist (geodesic x y t).point p.point ≤ ρ
  rw [geodesic_point x y ht]
  exact cap_of_dist_add p.point _ _ _ hρ hx hy (segment (short x y) ht).2.2.2

/-- **The curvature bounds of a cap**: the three comparison inequalities for every pair of
bounds `κmin ≤ 1 ≤ κmax`. -/
theorem curvatureBounds (c : Sphere V) (hr : r < π / 2) {κmin κmax : ℝ} (hmin : κmin ≤ 1)
    (hmax : 1 ≤ κmax) : CurvatureBounds (Cap c r hr) κmin κmax :=
  (curvatureBounds_mono 1 1 _ _ hmin hmax).2.2.2 (curvature c hr)

end Cap

end Sphere

/-- **Caps of curvature `1 / s²`.** A cap scaled by `s > 0` satisfies the three comparison
inequalities for all curvature bounds `κmin ≤ 1 / s² ≤ κmax`. -/
theorem sphere_scaled {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : Sphere V) {r : ℝ} (hr : r < π / 2) {s : ℝ} [Fact (0 < s)] {κmin κmax : ℝ}
    (hmin : κmin ≤ 1 / s ^ 2) (hmax : 1 / s ^ 2 ≤ κmax) :
    CurvatureBounds (Scaled s (Sphere.Cap c r hr)) κmin κmax :=
  (curvatureBounds_mono _ _ _ _ hmin hmax).2.2.2 (Scaled.curvatureBounds (Sphere.Cap.curvature c hr))

/-- **Products of positive and negative curvature.** The product of a cap scaled by `s` and the
hyperbolic space over `W` scaled by `s'` satisfies the three comparison inequalities for all
curvature bounds `κmin ≤ -1 / s'²` and `κmax ≥ 1 / s²`. -/
theorem curvature_mixed {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c : Sphere V) {r : ℝ}
    (hr : r < π / 2) {s s' : ℝ} [Fact (0 < s)] [Fact (0 < s')] {κmin κmax : ℝ}
    (hmin : κmin ≤ -(1 / s' ^ 2)) (hmax : 1 / s ^ 2 ≤ κmax) :
    CurvatureBounds (GProd (Scaled s (Sphere.Cap c r hr)) (Scaled s' (Hyperbolic W)))
      κmin κmax := by
  have h0 : -(1 / s' ^ 2) ≤ (0 : ℝ) := neg_nonpos.mpr (by positivity)
  have h1 : (0 : ℝ) ≤ 1 / s ^ 2 := by positivity
  exact (product_curvature _ _).2.2.2
    (sphere_scaled c hr (hmin.trans (h0.trans h1)) hmax)
    (hyperbolic_scaled hmin (h0.trans (h1.trans hmax)))

end Lemmata.ConstantCurvature
