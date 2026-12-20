module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

/-!
# The unit sphere with the angular distance

The points of `Sphere V` are the unit vectors of a real inner product space `V`, and the
distance of two points is the angle between them. The type is a structure of its own, so that
the angular distance does not compete with the distance of `V` that `Metric.sphere` inherits.
Two facts about caps of radius below `π / 2` are proved here: they contain no antipodal pair,
and they contain every point of a shortest arc between two of their points.
-/

namespace Lemmata.ConstantCurvature

open InnerProductGeometry
open scoped RealInnerProductSpace

/-- A point of the unit sphere of `V`, with the angular distance. -/
@[ext] structure Sphere (V : Type*) [NormedAddCommGroup V] where
  /-- The unit vector of the point. -/
  vec : V
  unit : ‖vec‖ = 1

namespace Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The angular distance**: the angle between the unit vectors. -/
noncomputable instance metricSpace : MetricSpace (Sphere V) where
  dist x y := angle x.vec y.vec
  dist_self x := angle_self (fun h => by simpa [h] using x.unit)
  dist_comm x y := angle_comm _ _
  dist_triangle x y z := angle_le_angle_add_angle x.vec y.vec z.vec
  eq_of_dist_eq_zero {x y} h := Sphere.ext (eq_of_angle_eq_zero_of_norm_eq h (x.unit.trans y.unit.symm))

/-- In a cap of radius below `π / 2`, two points have distance below `π`: no two points are
antipodal. -/
theorem dist_lt_pi_in_cap (c x y : Sphere V) {r : ℝ} (hr : r < Real.pi / 2)
    (hx : dist x c ≤ r) (hy : dist y c ≤ r) : dist x y < Real.pi := by
  linarith only [dist_triangle x c y, dist_comm c y, hx, hy, hr]

@[simp] theorem cos_dist (x y : Sphere V) : Real.cos (dist x y) = ⟪x.vec, y.vec⟫ :=
  (inner_eq_cos_angle_of_norm_eq_one x.unit y.unit).symm

/-- A cap of radius below `π / 2` contains every point `z` between two of its points `x`, `y`,
in the sense `d(x, y) = d(x, z) + d(z, y)`. -/
theorem cap_of_dist_add (c x y z : Sphere V) {r : ℝ} (hr : r < Real.pi / 2)
    (hx : dist x c ≤ r) (hy : dist y c ≤ r) (hz : dist x y = dist x z + dist z y) :
    dist z c ≤ r := by
  have hz₀ : z.vec ≠ 0 := fun h => by simpa [h] using z.unit
  have hpi : angle x.vec y.vec ≠ Real.pi := (dist_lt_pi_in_cap c x y hr hx hy).ne
  have he : angle x.vec y.vec = angle x.vec z.vec + angle z.vec y.vec := hz
  have hsp := ((angle_eq_angle_add_angle_iff hz₀).mp he).resolve_left hpi
  rw [Submodule.mem_span_pair] at hsp
  obtain ⟨a, b, hab⟩ := hsp
  have hr₀ : 0 ≤ r := dist_nonneg.trans hx
  have hrp : r ≤ Real.pi := by linarith only [hr, Real.pi_pos]
  have hcr : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hr₀, Real.pi_pos], hr.le⟩
  have hxc : Real.cos r ≤ ⟪x.vec, c.vec⟫ := by
    rw [← cos_dist]
    exact Real.strictAntiOn_cos.antitoneOn ⟨dist_nonneg, hx.trans hrp⟩ ⟨hr₀, hrp⟩ hx
  have hyc : Real.cos r ≤ ⟪y.vec, c.vec⟫ := by
    rw [← cos_dist]
    exact Real.strictAntiOn_cos.antitoneOn ⟨dist_nonneg, hy.trans hrp⟩ ⟨hr₀, hrp⟩ hy
  have hl : (1 : ℝ) ≤ a + b := by
    have H := norm_add_le (a • x.vec) (b • y.vec)
    rw [hab, z.unit, NNReal.smul_def, NNReal.smul_def, norm_smul, norm_smul, x.unit, y.unit] at H
    have ha : 0 ≤ (a : ℝ) := by positivity
    have hb : 0 ≤ (b : ℝ) := by positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, mul_one] using H
  have H := add_le_add (mul_le_mul_of_nonneg_left hxc a.2) (mul_le_mul_of_nonneg_left hyc b.2)
  have H' := mul_le_mul_of_nonneg_right hl hcr
  apply (Real.strictAntiOn_cos.le_iff_ge ⟨hr₀, hrp⟩
    ⟨dist_nonneg, angle_le_pi z.vec c.vec⟩).mp
  rw [cos_dist, ← hab, inner_add_left, NNReal.smul_def, NNReal.smul_def, real_inner_smul_left, real_inner_smul_left]
  calc
    Real.cos r = 1 * Real.cos r := (one_mul _).symm
    _ ≤ (↑a + ↑b) * Real.cos r := H'
    _ = ↑a * Real.cos r + ↑b * Real.cos r := add_mul _ _ _
    _ ≤ ↑a * ⟪x.vec, c.vec⟫ + ↑b * ⟪y.vec, c.vec⟫ := H

end Sphere
end Lemmata.ConstantCurvature
