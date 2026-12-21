module

public import Lemmata.ConstantCurvature.Sphere.Circle

@[expose] public section

/-!
# Parallel transport on the sphere

The transport from `x` to `y` along the shorter arc is the rotation of the plane of `x` and
`y` that takes `x` to `y`, fixing the vectors orthogonal to both:
`w ↦ w - (⟪y, w⟫ / (1 + ⟪x, y⟫)) (x + y)`. It maps the tangent space at `x` isometrically onto
the tangent space at `y`, its inverse is the transport from `y` to `x`, and it takes `log_x y`
to `-log_y x`.
-/

namespace Lemmata.ConstantCurvature.Sphere

open Real
open scoped RealInnerProductSpace

noncomputable section Rotation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The ambient transport** from `x` to `y`: `w ↦ w - (⟪y, w⟫ / (1 + ⟪x, y⟫)) (x + y)`. -/
def move (x y : Sphere V) : V →ₗ[ℝ] V where
  toFun w := w - (⟪y.vec,w⟫/(1+⟪x.vec,y.vec⟫)) • (x.vec+y.vec)
  map_add' v w := by rw [inner_add_right,add_div,add_smul]; abel
  map_smul' c w := by rw [RingHom.id_apply,real_inner_smul_right,mul_div_assoc]; module

theorem move_apply (x y : Sphere V) (w : V) :
    move x y w = w - (⟪y.vec,w⟫/(1+⟪x.vec,y.vec⟫)) • (x.vec+y.vec) := rfl

variable {x y : Sphere V}

theorem denom (h : dist x y < π) : 0 < 1+⟪x.vec,y.vec⟫ := by
  have hh := strictAntiOn_cos ⟨dist_nonneg,h.le⟩ ⟨pi_pos.le,le_rfl⟩ h
  rw [cos_pi,cos_dist] at hh
  linarith

theorem move_tangent (h : dist x y < π) (w : V) : ⟪y.vec,move x y w⟫ = 0 := by
  rw [move_apply,inner_sub_right,real_inner_smul_right,inner_add_right,self,real_inner_comm x.vec,
    add_comm ⟪x.vec,y.vec⟫,div_mul_cancel₀ _ (denom h).ne',sub_self]

theorem move_inner (h : dist x y < π) {v w : V} (hv : ⟪x.vec,v⟫ = 0) (hw : ⟪x.vec,w⟫ = 0) :
    ⟪move x y v,move x y w⟫ = ⟪v,w⟫ := by
  have hd := (denom h).ne'
  simp only [move_apply,inner_sub_left,inner_sub_right,inner_add_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x.vec y.vec,real_inner_comm x.vec v,
    real_inner_comm y.vec v,hv,hw,self]
  field_simp
  ring

theorem move_back (h : dist x y < π) {v : V} (hv : ⟪x.vec,v⟫ = 0) : move y x (move x y v) = v := by
  have e : ⟪x.vec,move x y v⟫ = -⟪y.vec,v⟫ := by
    rw [move_apply,inner_sub_right,real_inner_smul_right,inner_add_right,self,hv,
      div_mul_cancel₀ _ (denom h).ne',zero_sub]
  rw [move_apply y x,e,real_inner_comm x.vec y.vec,move_apply,neg_div]; module

theorem move_fix (x y : Sphere V) {v : V} (hv : ⟪y.vec,v⟫ = 0) : move x y v = v := by
  rw [move_apply,hv,zero_div,zero_smul,sub_zero]

theorem move_log (h : dist x y < π) : move x y (logVec x y : V) = -(logVec y x : V) := by
  have he : ⟪y.vec,y.vec - cos (dist x y) • x.vec⟫ / (1+⟪x.vec,y.vec⟫) = 1-cos (dist x y) := by
    rw [div_eq_iff (denom h).ne',inner_sub_right,real_inner_smul_right,self,real_inner_comm x.vec,cos_dist]
    ring
  simp only [logVec,map_smul,dist_comm y x]
  rw [move_apply,he]; module

/-- **Parallel transport** along the shorter arc from `x` to `y`, for `d(x, y) < π`: the
ambient transport, as a linear isometry from the tangent space at `x` to that at `y`. -/
def parallel (h : dist x y < π) : tangent x →ₗᵢ[ℝ] tangent y :=
  LinearMap.isometryOfInner (((move x y).comp (tangent x).subtype).codRestrict (tangent y)
    (fun v => move_tangent h v)) (fun v w => move_inner h (normal x v) (normal x w))

theorem parallel_apply (h : dist x y < π) (v : tangent x) :
    (parallel h v : V) = (v:V) - (⟪y.vec,(v:V)⟫/(1+⟪x.vec,y.vec⟫)) • (x.vec+y.vec) := rfl

theorem parallel_log (h : dist x y < π) : parallel h (logVec x y) = -logVec y x :=
  Subtype.ext (move_log h)

theorem parallel_back (h : dist x y < π) (h' : dist y x < π) (v : tangent x) :
    parallel h' (parallel h v) = v := Subtype.ext (move_back h (normal x v))

theorem parallel_self (h : dist x x < π) (v : tangent x) : parallel h v = v :=
  Subtype.ext (move_fix x x (normal x v))

theorem Circle.move_vel (C : Circle x) {s : ℝ} (hs : 0 ≤ s) (h : s < π) :
    move (C.pt s) x (C.vel s) = C.u := by
  rcases hs.eq_or_lt with he|he
  · rw [← he,C.pt_zero,C.vel_zero,move_fix _ _ C.perp]
  have hd : dist (C.pt s) x < π := by
    have H := C.length (s := 0) (t := s) (by rw [sub_zero,abs_of_nonneg hs]; exact h.le)
    rw [C.pt_zero,sub_zero,abs_of_nonneg hs] at H
    rwa [dist_comm,H]
  have e := move_log hd
  rw [C.to_base hs h,C.from_base hs h,map_smul,neg_smul,neg_inj] at e
  exact smul_right_injective V he.ne' e

end Rotation
end Lemmata.ConstantCurvature.Sphere
