module

public import Lemmata.ConstantCurvature.Sphere.Variation
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The Hessian estimate along a great circle

If `d(C(t), p) ≤ D < π` on an arc, the derivative of the transported logarithm differs from
`-((1 + D cot D) / 2) u` by at most `(1 - D cot D) / 2` in norm. Integrating gives the Hessian
bound, and projecting on `u` gives both cosine inequalities.
-/

namespace Lemmata.ConstantCurvature.Sphere.Circle

open Real Lemmata.Riemannian
open scoped RealInnerProductSpace

noncomputable section Bounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x : Sphere V} (C : Circle x) (p : Sphere V)

/-- The derivative of the transported log plus the central linear term. -/
def centered (D t : ℝ) : V := C.field p t + ((1+xcot D)/2*t) • C.u

def rate (D t : ℝ) : V :=
  let h := factor (C.rad p t)
  (-(h*C.b p t)) • C.n p + (h*‖C.n p‖^2-1+(1+xcot D)/2) • C.u

theorem deriv_centered {D t : ℝ} (hu : C.rad p t < π) :
    HasDerivAt (C.centered p D) (C.rate p D t) t := by
  obtain ⟨_,hj,hn⟩ := C.differential p hu
  have hd := (hn.add (hj.smul_const C.u)).add
    (((hasDerivAt_id' t).const_mul ((1+xcot D)/2)).smul_const C.u)
  rw [mul_one,add_assoc (_ • C.n p),← add_smul] at hd
  exact hd

private theorem scalar {h a b d : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hd : h*(a+b^2) ≤ 1-d) :
    (-(h*b))^2*a + (h*a - 1 + (1+d)/2)^2 ≤ ((1-d)/2)^2 := by
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hh ha)]

/-- Pointwise Hessian estimate, including distances greater than `π/2`
where the lower bound is negative. -/
theorem rate_bound {D t : ℝ} (hd : C.rad p t ≤ D) (hu : D < π) :
    ‖C.rate p D t‖ ≤ (1-xcot D)/2 := by
  have h : 0 ≤ C.rad p t := dist_nonneg
  have hD := xcot_le_one (h.trans hd) hu
  have hf := factor_pos h (hd.trans_lt hu)
  have he := factor_id h (hd.trans_lt hu)
  rw [C.sin_sq] at he
  have hb : factor (C.rad p t)*(‖C.n p‖^2+C.b p t^2) ≤ 1-xcot D := by
    linarith only [he,xcot_anti h hd hu]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith only [hD]) two_ne_zero).mp ?_
  simp only [rate,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm C.u (C.n p),C.n_dir,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ← real_inner_self_eq_norm_sq C.u,C.unit,mul_zero,add_zero,mul_one]
  exact scalar (sq_nonneg _) hf hb

variable {D d : ℝ}

/-- The integrated Hessian estimate for every prefix of an arc on which the
distance to `p` is at most `D < π`. -/
theorem transported (hd : ∀ t ∈ Set.Icc (0:ℝ) d, C.rad p t ≤ D) (hu : D < π)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) d) :
    ‖C.field p t - C.field p 0 + ((1+xcot D)/2*t) • C.u‖ ≤ (1-xcot D)/2*t := by
  have hf : ∀ s ∈ Set.Icc (0:ℝ) d, HasDerivWithinAt (C.centered p D) (C.rate p D s) (Set.Icc 0 d) s :=
    fun s hs => (C.deriv_centered p ((hd s hs).trans_lt hu)).hasDerivWithinAt
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hf (fun s hs =>
    C.rate_bound p (hd s (Set.Ico_subset_Icc_self hs)) hu) t ht
  rw [centered,centered,mul_zero,zero_smul,add_zero,sub_zero,add_sub_right_comm] at H
  exact H

private theorem increasing {f f' : ℝ → ℝ} (hd : 0 ≤ d)
    (hf : ∀ s ∈ Set.Icc (0:ℝ) d, HasDerivAt f (f' s) s)
    (hs : ∀ s ∈ Set.Icc (0:ℝ) d, 0 ≤ f' s) : f 0 ≤ f d := by
  have hm : MonotoneOn f (Set.Icc 0 d) := monotoneOn_of_deriv_nonneg (convex_Icc 0 d)
    (fun s h => (hf s h).continuousAt.continuousWithinAt)
    (fun s h => (hf s (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun s h => by rw [(hf s (interior_subset h)).deriv];exact hs s (interior_subset h))
  exact hm ⟨le_rfl,hd⟩ ⟨hd,le_rfl⟩ hd

/-- Both cosine comparisons from one bound on the transported gradient. -/
theorem quadratic (h : 0 ≤ d) (hd : ∀ t ∈ Set.Icc (0:ℝ) d, C.rad p t ≤ D) (hu : D < π) :
    xcot D*d^2 + C.rad p 0^2 - C.rad p d^2 ≤ 2*d*C.j p 0 ∧
      2*d*C.j p 0 ≤ d^2 + C.rad p 0^2 - C.rad p d^2 := by
  have hn : ‖C.u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,C.unit,one_pow]
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) d) :
      C.j p 0 - t ≤ C.j p t ∧ C.j p t ≤ C.j p 0 - xcot D*t := by
    have H := abs_real_inner_le_norm C.u (C.field p t - C.field p 0 + ((1+xcot D)/2*t) • C.u)
    rw [inner_add_right,inner_sub_right,C.field_proj,C.field_proj,real_inner_smul_right,
      C.unit,hn,one_mul,mul_one] at H
    obtain ⟨hl,hr⟩ := abs_le.mp (H.trans (C.transported p hd hu ht))
    constructor <;> linarith only [hl,hr]
  have der (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) d) := (C.differential p ((hd t ht).trans_lt hu)).1
  have h₁ : ∀ t ∈ Set.Icc (0:ℝ) d, HasDerivAt
      (fun s => C.rad p s^2+2*C.j p 0*s-xcot D*s^2) (-2*C.j p t + 2*C.j p 0-2*xcot D*t) t := by
    intro t ht
    convert ((der t ht).add ((hasDerivAt_id' t).const_mul (2*C.j p 0))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (xcot D)) using 1
    norm_num;ring
  have h₂ : ∀ t ∈ Set.Icc (0:ℝ) d, HasDerivAt
      (fun s => s^2-2*C.j p 0*s-C.rad p s^2) (2*t-2*C.j p 0+2*C.j p t) t := by
    intro t ht
    convert (((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul (2*C.j p 0))).sub
      (der t ht) using 1
    norm_num
  have lo := increasing h h₁ (fun t ht => by linarith only [(hb t ht).2])
  have up := increasing h h₂ (fun t ht => by linarith only [(hb t ht).1])
  constructor <;> linarith only [lo,up]

end Bounds
end Lemmata.ConstantCurvature.Sphere.Circle
