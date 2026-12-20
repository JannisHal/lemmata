module

public import Lemmata.ConstantCurvature.Sphere.Tangent

@[expose] public section

/-!
# Great circles

A unit vector `u` orthogonal to `x` gives the great circle `t ↦ cos t · x + sin t · u`, with
unit speed for the angular distance. Along it, the logarithm of one point at another is the
signed arc length times the unit velocity. Every shorter arc lies on such a circle, which
gives the laws of the geodesics: the logarithms at the endpoints and at the points of the arc.
-/

namespace Lemmata.ConstantCurvature.Sphere

open Real
open scoped RealInnerProductSpace

noncomputable section Circle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An oriented great circle based at `x`, specified by a unit tangent. -/
structure Circle (x : Sphere V) where
  u : V
  perp : ⟪x.vec,u⟫ = 0
  unit : ⟪u,u⟫ = 1

namespace Circle

variable {x : Sphere V} (C : Circle x)

theorem perp' : ⟪C.u,x.vec⟫ = 0 := (real_inner_comm _ _).trans C.perp

/-- Unit-speed great circle in the angular metric. -/
def pt (s : ℝ) : Sphere V :=
  ⟨cos s • x.vec + sin s • C.u,by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      self,C.unit,C.perp,C.perp']
    linarith only [cos_sq_add_sin_sq s]⟩

/-- Unit tangent at arc length `s`, in ambient coordinates. -/
def vel (s : ℝ) : V := -sin s • x.vec + cos s • C.u

theorem point (s : ℝ) : (C.pt s).vec = cos s • x.vec + sin s • C.u := rfl

@[simp] theorem pt_zero : C.pt 0 = x := by apply Sphere.ext; simp [point]

@[simp] theorem vel_zero : C.vel 0 = C.u := by simp [vel]

theorem dot (s t : ℝ) : ⟪(C.pt s).vec,(C.pt t).vec⟫ = cos (t-s) := by
  simp only [point,cos_sub,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    self,C.unit,C.perp,C.perp']
  ring

theorem length {s t : ℝ} (h : |t-s| ≤ π) : dist (C.pt s) (C.pt t) = |t-s| :=
  dist_of_cos (abs_nonneg _) h ((C.dot s t).trans (cos_abs _).symm)

theorem shift (s t : ℝ) :
    (C.pt t).vec - cos (t-s) • (C.pt s).vec = sin (t-s) • C.vel s := by
  have hc : cos t = cos s * cos (t-s) - sin s * sin (t-s) := by
    rw [← cos_add,add_sub_cancel]
  have hs : sin t = sin s * cos (t-s) + cos s * sin (t-s) := by
    rw [← sin_add,add_sub_cancel]
  rw [point,point,hc,hs,vel]
  module

/-- The signed distance along a shorter arc times its unit tangent. -/
theorem log_pt {s t : ℝ} (h : |t-s| < π) :
    (logVec (C.pt s) (C.pt t) : V) = (t-s) • C.vel s := by
  have hs : sinc |t-s| = sinc (t-s) := by
    rcases le_total 0 (t-s) with H|H
    · rw [abs_of_nonneg H]
    · rw [abs_of_nonpos H,sinc_neg]
  have hn : sinc (t-s) ≠ 0 := by rw [← hs]; exact (sinc_pos (abs_nonneg _) h).ne'
  simp only [logVec,C.length h.le,cos_abs,C.shift,hs,← sinc_times (t-s)]
  rw [mul_smul,inv_smul_smul₀ hn]

theorem from_base {s : ℝ} (hs : 0 ≤ s) (h : s < π) : (logVec x (C.pt s) : V) = s • C.u := by
  have H := C.log_pt (s := 0) (t := s) (by rwa [sub_zero,abs_of_nonneg hs])
  rw [pt_zero,sub_zero,vel_zero] at H
  exact H

theorem to_base {s : ℝ} (hs : 0 ≤ s) (h : s < π) : (logVec (C.pt s) x : V) = -s • C.vel s := by
  have H := C.log_pt (s := s) (t := 0) (by rwa [zero_sub,abs_neg,abs_of_nonneg hs])
  simpa only [pt_zero,zero_sub] using H

end Circle

/-- No dimension assumption is needed: only a nonconstant segment needs a unit direction. -/
theorem exists_circle {x y : Sphere V} (hd : 0 < dist x y) (hu : dist x y < π) :
    ∃ C : Circle x, C.pt (dist x y) = y ∧ (logVec x y : V) = dist x y • C.u ∧
      ∀ t : ℝ, 0 ≤ t → expPt x (t • logVec x y) = C.pt (t * dist x y) := by
  let u := (dist x y)⁻¹ • (logVec x y : V)
  have hn : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Submodule.norm_coe,norm_logVec hu,
      Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hd.ne']
  have hp : ⟪x.vec,u⟫ = 0 := by unfold u; rw [real_inner_smul_right,normal,mul_zero]
  let C : Circle x := ⟨u,hp,by rw [real_inner_self_eq_norm_sq,hn,one_pow]⟩
  have hl : (logVec x y : V) = dist x y • C.u := (smul_inv_smul₀ hd.ne' _).symm
  have he (t : ℝ) (ht : 0 ≤ t) : expPt x (t • logVec x y) = C.pt (t * dist x y) := by
    have H : ‖t • logVec x y‖ = t * dist x y := by rw [norm_smul,Real.norm_of_nonneg ht,norm_logVec hu]
    apply Sphere.ext
    simp only [expPt,H,Submodule.coe_smul,hl,C.point,smul_smul,sinc_times]
  refine ⟨C,?_,hl,he⟩
  simpa only [one_smul,one_mul,expPt_logVec hu] using (he 1 zero_le_one).symm

/-- The logarithms at both endpoints and the intermediate point of a shorter arc. -/
theorem segment {x y : Sphere V} (hu : dist x y < π) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : (
    let z := expPt x (t • logVec x y)
    logVec x z = t • logVec x y ∧ logVec y z = (1-t) • logVec y x ∧
    t • logVec z y + (1-t) • logVec z x = 0 ∧ dist x y = dist x z + dist z y) := by
  dsimp only
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with h|h
  · rw [dist_eq_zero.mp h.symm,logVec_self,smul_zero,expPt_zero]; simp
  obtain ⟨C,hy,hlog,he⟩ := exists_circle h hu
  have ha := mul_nonneg ht.1 h.le
  have hb := mul_le_of_le_one_left h.le ht.2
  have h₁ : |t*dist x y - dist x y| < π := by rw [abs_of_nonpos (sub_nonpos.mpr hb)]; linarith
  have h₂ : |dist x y - t*dist x y| < π := by rwa [abs_sub_comm]
  rw [he t ht.1]
  have hr := C.log_pt h₁
  have hl := C.log_pt h₂
  have hr' := C.to_base h.le hu
  have ht' := C.to_base ha (hb.trans_lt hu)
  have hd := C.length h₂.le
  have hx := C.length (t := t*dist x y) (s := 0) (by rw [sub_zero,abs_of_nonneg ha];exact hb.trans hu.le)
  rw [hy] at hr hl hr' hd
  rw [C.pt_zero,sub_zero,abs_of_nonneg ha] at hx
  refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_,?_⟩
  · rw [C.from_base ha (hb.trans_lt hu),Submodule.coe_smul,hlog,mul_smul]
  · rw [hr,Submodule.coe_smul,hr']; module
  · rw [Submodule.coe_add,Submodule.coe_smul,Submodule.coe_smul,hl,ht',Submodule.coe_zero]; module
  · rw [hd,hx,abs_of_nonneg (sub_nonneg.mpr hb)]; ring

end Circle
end Lemmata.ConstantCurvature.Sphere
