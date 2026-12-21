module

public import Lemmata.RiemannianStronglyConvexSets.Proof.Double

@[expose] public section

/-!
# Balls in the model spaces

In a cap of the sphere, a ball of radius `ρ ∈ (0, π/2)` is geodesically `cot ρ / 2`-strongly
convex; in hyperbolic space, a ball of radius `ρ > 0` is geodesically
`1 / (2 ρ √ζ_{3ρ/2})`-strongly convex. Both follow from the theorem on sublevel sets applied to
half the squared distance, whose gradient bound holds with equality.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian Lemmata.ConstantCurvature Real
open scoped RealInnerProductSpace

theorem sq_half_le_iff {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) :
    a ^ 2 / 2 ≤ 0 + ρ ^ 2 / 2 ↔ a ≤ ρ := by
  rw [zero_add, div_le_div_iff_of_pos_right two_pos, pow_le_pow_iff_left₀ ha hρ two_ne_zero]

/-- The sublevel set of half the squared distance is the closed ball. -/
theorem sublevel_sqDist {M : Type*} [MetricSpace M] (p : M) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    {x : M | dist x p ^ 2 / 2 ≤ 0 + ρ ^ 2 / 2} = {x | dist x p ≤ ρ} := by
  ext x
  change dist x p ^ 2 / 2 ≤ 0 + ρ ^ 2 / 2 ↔ dist x p ≤ ρ
  rw [zero_add, div_le_div_iff_of_pos_right two_pos,
    pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero]

/-- The gradient bound for half the squared distance: `d(x, p) = 2 K √(d(x, p)² / 2)` for
`K = √(1/2)`, and `≤` for every `K ≥ √(1/2)`. -/
theorem grad_sqDist_le {a K : ℝ} (ha : 0 ≤ a) (hK : 1 / 2 ≤ K ^ 2) (hK0 : 0 ≤ K) :
    a ≤ 2 * 1 * K * √(a ^ 2 / 2 - 0) := by
  have h1 : √(a ^ 2 / 2 - 0) = a * √(1 / 2) := by
    rw [sub_zero, show a ^ 2 / 2 = a ^ 2 * (1 / 2) by ring, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha]
  rw [h1]
  have h2 : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h3 : √(1 / 2) ≤ K := by
    rw [← Real.sqrt_sq hK0]; exact Real.sqrt_le_sqrt hK
  have h4 : 0 ≤ √(1 / 2) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg ha h4)]

section Cap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : Sphere V} {r : ℝ}
  {hr : r < π / 2}

/-- **Balls in a cap are geodesically strongly convex**: in a cap of the sphere, the ball of
radius `ρ ∈ (0, π/2)` around a point is geodesically `cot ρ / 2`-strongly convex with respect to
the angular distance. -/
theorem cap_ball_stronglyConvex (p : Sphere.Cap c r hr) {ρ : ℝ} (hρ : 0 < ρ) (hρπ : ρ < π / 2) :
    GeodesicStronglyConvex dist {x : Sphere.Cap c r hr | dist x p ≤ ρ} (Real.cot ρ / 2) := by
  have hd : DistanceEquivalence (dist : Sphere.Cap c r hr → _ → ℝ) 1 1 := fun x y => by
    rw [norm_logMap, one_mul]; exact ⟨le_rfl, le_rfl⟩
  set Q := {x : Sphere.Cap c r hr | dist x p ≤ ρ} with hQ
  have hQconv : GConvexSet Q := Sphere.Cap.gConvexSet_ball p (by linarith)
  have hmod : 0 ≤ delta 1 ρ := by
    rw [delta_eq, ite_eq_left zero_lt_one, Real.sqrt_one, mul_one, xcot_of_ne hρ.ne']
    have hs := sin_pos_of_pos_of_lt_pi hρ (by linarith)
    have hc := cos_nonneg_of_mem_Icc ⟨by linarith, hρπ.le⟩
    positivity
  have hconv : StronglyConvexWrt dist {x : Sphere.Cap c r hr | dist x p ^ 2 / 2 ≤ 0 + ρ ^ 2 / 2}
      (fun y => dist y p ^ 2 / 2) (delta 1 ρ) := by
    rw [sublevel_sqDist p hρ.le]
    have h1 := (Sphere.Cap.lower c hr).stronglyGConvexOn_sqDist p (X := Q) (D := ρ)
      (fun x hx y hy t ht => by rw [dist_comm]; exact hQconv x hx y hy t ht)
      (fun _ => by rw [Real.sqrt_one, mul_one]; linarith [pi_pos])
    exact StronglyGConvexOn.stronglyGeodesicallyConvexOn h1 hQconv
  have hK : 0 < √(1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hK2 : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsm := (Sphere.Cap.upper c hr).gSmoothOn_sqDist p (2 * r)
  rw [zeta_of_nonneg zero_le_one] at hsm
  have hmain := sublevel_stronglyConvex hd one_pos (s := ρ ^ 2 / 2) (by positivity) hK
    (by rw [hK2]; norm_num) hmod hconv (fun x _ => by positivity)
    (fun x _ => by
      rw [norm_neg, norm_logMap]
      exact grad_sqDist_le dist_nonneg (by rw [hK2]) hK.le)
    (N := Set.univ)
    (fun x _ z _ => hsm x (Metric.mem_closedBall.mpr (Sphere.Cap.diameter x p))
      z (Metric.mem_closedBall.mpr (Sphere.Cap.diameter z p)))
    (fun _ _ _ _ _ _ _ _ => trivial)
  rw [sublevel_sqDist p hρ.le] at hmain
  have he : delta 1 ρ / (4 * √(1 / 2) * √(ρ ^ 2 / 2)) = Real.cot ρ / 2 := by
    have hs := (sin_pos_of_pos_of_lt_pi hρ (by linarith)).ne'
    have e1 : √(ρ ^ 2 / 2) = ρ * √(1 / 2) := by
      rw [show ρ ^ 2 / 2 = ρ ^ 2 * (1 / 2) by ring, Real.sqrt_mul (sq_nonneg ρ),
        Real.sqrt_sq hρ.le]
    rw [delta_eq, ite_eq_left zero_lt_one, Real.sqrt_one, mul_one, xcot_of_ne hρ.ne', e1,
      Real.cot_eq_cos_div_sin]
    have e2 : 4 * √(1 / 2) * (ρ * √(1 / 2)) = 2 * ρ := by nlinarith [hK2]
    rw [e2]
    field_simp
  rwa [he] at hmain

end Cap

section Hyperbolic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Balls in hyperbolic space are geodesically strongly convex**: in hyperbolic space of
curvature `-1`, the ball of radius `ρ > 0` around a point is geodesically
`1 / (2 ρ √ζ_{3ρ/2})`-strongly convex, with `ζ_r = r coth r`. -/
theorem hyperbolic_ball_stronglyConvex (p : Hyperbolic V) {ρ : ℝ} (hρ : 0 < ρ) :
    GeodesicStronglyConvex dist {x : Hyperbolic V | dist x p ≤ ρ}
      (1 / (2 * ρ * √(zeta (-1) (3 * ρ / 2)))) := by
  have hd : DistanceEquivalence (dist : Hyperbolic V → _ → ℝ) 1 1 := fun x y => by
    rw [norm_logMap, one_mul]; exact ⟨le_rfl, le_rfl⟩
  set Z := zeta (-1) (3 * ρ / 2) with hZ
  have hZ1 : 1 ≤ Z := one_le_zeta _ (by positivity)
  set Q := {x : Hyperbolic V | dist x p ≤ ρ} with hQ
  have hQconv : GConvexSet Q := by
    have := (Hyperbolic.cosineLower (V := V)).gConvexSet_closedBall (by norm_num) p ρ
    simpa [Metric.closedBall] using this
  have hconv : StronglyConvexWrt dist {x : Hyperbolic V | dist x p ^ 2 / 2 ≤ 0 + ρ ^ 2 / 2}
      (fun y => dist y p ^ 2 / 2) 1 := by
    rw [sublevel_sqDist p hρ.le]
    have h1 := (Hyperbolic.cosineLower (V := V)).stronglyGConvexOn_sqDist_of_nonpos
      (by norm_num) p Q
    exact StronglyGConvexOn.stronglyGeodesicallyConvexOn h1 hQconv
  have hK : 0 < √(Z / 2) := Real.sqrt_pos.mpr (by positivity)
  have hK2 : √(Z / 2) ^ 2 = Z / 2 := Real.sq_sqrt (by positivity)
  have hsm := (Hyperbolic.cosineUpper (V := V)).gSmoothOn_sqDist p (3 * ρ / 2)
  have he : 4 * √(Z / 2) * √(ρ ^ 2 / 2) = 2 * ρ * √Z := by
    rw [show Z / 2 = Z * (1 / 2) by ring, show ρ ^ 2 / 2 = ρ ^ 2 * (1 / 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    have : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    calc 4 * (√Z * √(1 / 2)) * (ρ * √(1 / 2)) = 4 * ρ * √Z * √(1 / 2) ^ 2 := by ring
      _ = 2 * ρ * √Z := by rw [this]; ring
  have hmain := sublevel_stronglyConvex hd one_pos (s := ρ ^ 2 / 2) (by positivity) hK
    (by rw [hK2]; linarith [hZ]) zero_le_one hconv (fun x _ => by positivity)
    (fun x _ => by
      rw [norm_neg, norm_logMap]
      exact grad_sqDist_le dist_nonneg (by rw [hK2]; linarith) hK.le)
    (N := Metric.closedBall p (3 * ρ / 2))
    (fun x hx z hz => hsm x (Metric.mem_closedBall.mpr (by
      have := (sq_half_le_iff dist_nonneg hρ.le).mp hx; linarith)) z hz)
    (fun x y hx hy t ht z hz => by
      replace hx := (sq_half_le_iff dist_nonneg hρ.le).mp hx
      replace hy := (sq_half_le_iff dist_nonneg hρ.le).mp hy
      have hγ : dist (geodesic x y t) p ≤ ρ := hQconv x hx y hy t ht
      have hxy : dist x y ≤ 2 * ρ := by
        linarith [dist_triangle x p y, dist_comm p y]
      have htt : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have htt0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      rw [he] at hz
      have hsZ : 1 ≤ √Z := Real.one_le_sqrt.mpr hZ1
      have h1 : 1 / (2 * ρ * √Z) * (t * (1 - t)) * dist x y ^ 2 ≤ ρ / 2 := by
        have h2 : dist x y ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ dist_nonneg hxy 2
        have h3 : (t * (1 - t)) * dist x y ^ 2 ≤ ρ ^ 2 := by nlinarith
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        nlinarith
      rw [Metric.mem_closedBall]
      linarith [dist_triangle z (geodesic x y t) p, dist_comm z (geodesic x y t)])
  rw [sublevel_sqDist p hρ.le, he] at hmain
  exact hmain

end Hyperbolic

end Lemmata.RiemannianStronglyConvexSets
