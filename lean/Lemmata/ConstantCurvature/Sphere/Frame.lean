module

public import Lemmata.ConstantCurvature.Sphere.Transport

@[expose] public section

/-!
# The transported logarithm along a great circle

Fix a great circle `C` from `x` and a point `p`. At the point `C(t)` the logarithm of `p`,
transported back to `x`, is `ψ(t) n + j(t) u`: `n` is the part of `p` orthogonal to the plane
of the circle, `ψ(t) = d(C(t), p) / sin d(C(t), p)` and `j(t) = ψ(t) ⟪C'(t), p⟫`. This frame
turns the comparison inequalities into estimates for two real functions.
-/

namespace Lemmata.ConstantCurvature.Sphere.Circle

open Real Lemmata.Riemannian
open scoped RealInnerProductSpace

noncomputable section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x : Sphere V} (C : Circle x) (p : Sphere V)

/-- The two rotating coordinates of `p`, and its constant orthogonal remainder. -/
def a (t : ℝ) := ⟪(C.pt t).vec,p.vec⟫
def b (t : ℝ) := ⟪C.vel t,p.vec⟫
def n := p.vec - ⟪x.vec,p.vec⟫ • x.vec - ⟪C.u,p.vec⟫ • C.u

def rad (t : ℝ) := dist (C.pt t) p
def psi (t : ℝ) := (sinc (C.rad p t))⁻¹
def j (t : ℝ) := C.psi p t * C.b p t

/-- Coordinates of the parallel-transported logarithm in the frame at zero. -/
def field (t : ℝ) := C.psi p t • C.n p + C.j p t • C.u

theorem cos_rad (t : ℝ) : cos (C.rad p t) = C.a p t := cos_dist _ _

theorem a_eq (t : ℝ) : C.a p t = cos t * ⟪x.vec,p.vec⟫ + sin t * ⟪C.u,p.vec⟫ := by
  rw [a,point,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem b_eq (t : ℝ) : C.b p t = -sin t * ⟪x.vec,p.vec⟫ + cos t * ⟪C.u,p.vec⟫ := by
  rw [b,vel,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem n_base : ⟪x.vec,C.n p⟫ = 0 := by
  rw [n,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,C.perp,self];ring

theorem n_dir : ⟪C.u,C.n p⟫ = 0 := by
  rw [n,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,C.perp',C.unit];ring

theorem n_sq : ‖C.n p‖^2 = 1-⟪x.vec,p.vec⟫^2-⟪C.u,p.vec⟫^2 := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 1 [n]
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,C.n_base,C.n_dir,
    real_inner_comm _ p.vec,n,inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,self]
  ring

theorem sin_sq (t : ℝ) : sin (C.rad p t)^2 = ‖C.n p‖^2 + C.b p t^2 := by
  have h := sin_sq_add_cos_sq (C.rad p t)
  rw [C.cos_rad,C.a_eq] at h
  rw [C.n_sq,C.b_eq]
  linear_combination h - (⟪x.vec,p.vec⟫^2+⟪C.u,p.vec⟫^2) * sin_sq_add_cos_sq t

theorem split (t : ℝ) : p.vec - C.a p t • (C.pt t).vec = C.n p + C.b p t • C.vel t := by
  have h₁ : C.a p t * cos t + C.b p t * -sin t = ⟪x.vec,p.vec⟫ := by
    rw [C.a_eq,C.b_eq];linear_combination ⟪x.vec,p.vec⟫ * sin_sq_add_cos_sq t
  have h₂ : C.a p t * sin t + C.b p t * cos t = ⟪C.u,p.vec⟫ := by
    rw [C.a_eq,C.b_eq];linear_combination ⟪C.u,p.vec⟫ * sin_sq_add_cos_sq t
  rw [n,point,vel,← h₁,← h₂];module

/-- The normal part is fixed; the moving unit velocity transports to `u`. -/
theorem frame {t : ℝ} (ht : 0 ≤ t) (hu : t < π) :
    move (C.pt t) x (logVec (C.pt t) p : V) = C.field p t := by
  change move _ _ ((sinc (C.rad p t))⁻¹ • (p.vec - cos (C.rad p t) • (C.pt t).vec)) = _
  rw [C.cos_rad,C.split,map_smul,map_add,move_fix _ _ (C.n_base p),map_smul,C.move_vel ht hu,
    smul_add,smul_smul]
  rfl

theorem frame_zero : (logVec x p : V) = C.field p 0 := by
  have h := C.frame p le_rfl pi_pos
  rw [C.pt_zero,move_fix _ _ (normal x _)] at h
  exact h

theorem field_proj (t : ℝ) : ⟪C.u,C.field p t⟫ = C.j p t := by
  rw [field,inner_add_right,real_inner_smul_right,real_inner_smul_right,C.n_dir,C.unit,mul_zero,zero_add,mul_one]

theorem b_same (s t : ℝ) : C.b (C.pt t) s = sin (t-s) := by
  simp only [C.b_eq,point,inner_add_right,real_inner_smul_right,self,C.unit,C.perp,C.perp',sin_sub]
  ring

end Frame
end Lemmata.ConstantCurvature.Sphere.Circle
