module

public import Lemmata.ConstantCurvature.Sphere.Angular
public import Lemmata.Riemannian.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-!
# Tangent spaces, logarithm and exponential map of the sphere

The tangent space at a point `x` of the sphere is the hyperplane of the vectors orthogonal to
`x`, with the inner product of `V`. The logarithm of `y` at `x` is
`(y - cos d · x) / sinc d` with `d = d(x, y)`, and the exponential of a tangent vector `w` is
`cos ‖w‖ · x + sinc ‖w‖ · w`. Below the cut distance `π` they are inverse to each other.
-/

namespace Lemmata.ConstantCurvature.Sphere

open InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section Normal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The tangent space at `x`: the hyperplane of the vectors orthogonal to `x`. -/
def tangent (x : Sphere V) : Submodule ℝ V := LinearMap.ker (innerₗ V x.vec)

theorem normal (x : Sphere V) (w : tangent x) : ⟪x.vec,(w:V)⟫ = 0 := w.2

@[simp] theorem self (x : Sphere V) : ⟪x.vec,x.vec⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,x.unit,one_pow]

theorem dist_le_pi (x y : Sphere V) : dist x y ≤ π := angle_le_pi _ _

theorem dist_of_cos {x y : Sphere V} {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ π)
    (he : ⟪x.vec,y.vec⟫ = cos s) : dist x y = s :=
  strictAntiOn_cos.injOn ⟨dist_nonneg,dist_le_pi x y⟩ ⟨hs,hu⟩ ((cos_dist x y).trans he)

theorem sinc_times (s : ℝ) : sinc s * s = sin s := by
  by_cases hs : s = 0
  · simp [hs]
  rw [sinc_of_ne_zero hs,div_mul_cancel₀ _ hs]

theorem sinc_pos {s : ℝ} (hs : 0 ≤ s) (hu : s < π) : 0 < sinc s := by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  rw [sinc_of_ne_zero hs.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi hs hu) hs

/-- **The logarithm** of `y` at `x`: `(y - cos d · x) / sinc d` with `d = d(x, y)`. It is the
tangent vector of the shorter great-circle arc from `x` to `y` when `d < π`. -/
def logVec (x y : Sphere V) : tangent x :=
  ⟨(sinc (dist x y))⁻¹ • (y.vec - cos (dist x y) • x.vec),by
    change ⟪x.vec,(_ : V)⟫ = 0
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,cos_dist,self,mul_one,sub_self,mul_zero]⟩

theorem norm_logVec {x y : Sphere V} (hd : dist x y < π) : ‖logVec x y‖ = dist x y := by
  have h : ‖y.vec - cos (dist x y) • x.vec‖ = sin (dist x y) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sin_nonneg_of_mem_Icc ⟨dist_nonneg,hd.le⟩)).mp
    rw [norm_sub_sq_real,y.unit,real_inner_smul_right,real_inner_comm x.vec y.vec,
      ← cos_dist,norm_smul,x.unit,mul_one,Real.norm_eq_abs,sq_abs]
    linarith only [cos_sq_add_sin_sq (dist x y)]
  have hs := sinc_pos dist_nonneg hd
  change ‖(sinc (dist x y))⁻¹ • (y.vec - cos (dist x y) • x.vec)‖ = _
  rw [norm_smul,h,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← sinc_times,inv_mul_cancel_left₀ hs.ne']

@[simp] theorem logVec_self (x : Sphere V) : logVec x x = 0 :=
  norm_eq_zero.mp ((norm_logVec (by rw [dist_self]; exact pi_pos)).trans (dist_self _))

/-- **The exponential map** of the sphere: the point `cos ‖w‖ · x + sinc ‖w‖ · w` reached at
time `1` by the great circle from `x` with the initial velocity `w`. It is defined for every
tangent vector. -/
def expPt (x : Sphere V) (w : tangent x) : Sphere V :=
  ⟨cos ‖w‖ • x.vec + sinc ‖w‖ • (w:V),by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,normal,norm_smul,norm_smul,
      x.unit,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,mul_pow,sq_abs,Submodule.norm_coe,
      ← mul_pow,sinc_times]
    linarith only [cos_sq_add_sin_sq ‖w‖]⟩

@[simp] theorem expPt_zero (x : Sphere V) : expPt x 0 = x := by
  apply Sphere.ext; simp [expPt]

theorem dist_expPt (x : Sphere V) (w : tangent x) (h : ‖w‖ ≤ π) :
    dist x (expPt x w) = ‖w‖ := by
  apply dist_of_cos (norm_nonneg _) h
  simp only [expPt,inner_add_right,real_inner_smul_right,normal,self,mul_one,mul_zero,add_zero]

theorem logVec_expPt (x : Sphere V) (w : tangent x) (h : ‖w‖ < π) :
    logVec x (expPt x w) = w := by
  apply Subtype.ext
  simp only [logVec,dist_expPt x w h.le]
  change (sinc ‖w‖)⁻¹ • (cos ‖w‖ • x.vec + sinc ‖w‖ • (w:V) - cos ‖w‖ • x.vec) = _
  rw [add_sub_cancel_left,inv_smul_smul₀ (sinc_pos (norm_nonneg _) h).ne']

theorem expPt_logVec {x y : Sphere V} (h : dist x y < π) : expPt x (logVec x y) = y := by
  apply Sphere.ext
  simp only [expPt,norm_logVec h]
  change cos (dist x y) • x.vec + sinc (dist x y) •
    ((sinc (dist x y))⁻¹ • (y.vec - cos (dist x y) • x.vec)) = _
  rw [smul_inv_smul₀ (sinc_pos dist_nonneg h).ne',add_sub_cancel]

end Normal
end Lemmata.ConstantCurvature.Sphere
