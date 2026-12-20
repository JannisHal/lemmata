module

public import Lemmata.ConstantCurvature.Sphere.Frame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Derivatives along a great circle

With `ρ(t) = d(C(t), p)` and `h = (1 - ρ cot ρ) / sin² ρ`, the functions of the frame satisfy
`(ρ²)' = -2 j`, `j' = h ‖n‖² - 1` and `(ψ n)' = -h ⟪C', p⟫ n`, as long as `ρ < π`. At the
point `p` itself, where `arccos` is not differentiable, the derivatives are computed
separately.
-/

namespace Lemmata.ConstantCurvature.Sphere.Circle

open Real Lemmata.Riemannian Filter
open scoped RealInnerProductSpace Topology

noncomputable section Differential

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x : Sphere V} (C : Circle x) (p : Sphere V)

/-- The factor multiplying the transverse squared length in the second derivative.
Its assigned value at the origin is irrelevant as the transverse vector then vanishes. -/
def factor (s : ℝ) := (1-xcot s)/sin s^2

theorem factor_pos {s : ℝ} (hs : 0 ≤ s) (hu : s < π) : 0 ≤ factor s :=
  div_nonneg (sub_nonneg.mpr (xcot_le_one hs hu)) (sq_nonneg _)

theorem factor_id {s : ℝ} (hs : 0 ≤ s) (hu : s < π) : factor s * sin s^2 = 1-xcot s := by
  rcases hs.eq_or_lt with h|h
  · simp [← h,xcot_zero]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (sin_pos_of_pos_of_lt_pi h hu).ne')

theorem deriv_a (t : ℝ) : HasDerivAt (C.a p) (C.b p t) t := by
  simp only [funext (C.a_eq p),C.b_eq]
  exact ((hasDerivAt_cos t).mul_const _).add ((hasDerivAt_sin t).mul_const _)

theorem deriv_b (t : ℝ) : HasDerivAt (C.b p) (-C.a p t) t := by
  rw [funext (C.b_eq p),C.a_eq]
  convert ((hasDerivAt_sin t).neg.mul_const ⟪x.vec,p.vec⟫).add
    ((hasDerivAt_cos t).mul_const ⟪C.u,p.vec⟫) using 1
  ring

theorem rad_eq (t : ℝ) : C.rad p t = arccos (C.a p t) := by
  rw [← C.cos_rad,arccos_cos (show 0 ≤ C.rad p t from dist_nonneg) (dist_le_pi _ _)]

theorem deriv_rad {t : ℝ} (h : 0 < C.rad p t) (hu : C.rad p t < π) :
    HasDerivAt (C.rad p) (-C.b p t / sin (C.rad p t)) t := by
  have hs := sin_pos_of_pos_of_lt_pi h hu
  have he : 1-C.a p t^2 = sin (C.rad p t)^2 := by
    rw [← C.cos_rad];linarith only [sin_sq_add_cos_sq (C.rad p t)]
  have h₁ : C.a p t ≠ -1 := by intro hh; rw [hh] at he; nlinarith only [hs,he]
  have h₂ : C.a p t ≠ 1 := by intro hh; rw [hh] at he; nlinarith only [hs,he]
  have hd := (hasDerivAt_arccos h₁ h₂).comp t (C.deriv_a p t)
  rw [he,sqrt_sq hs.le] at hd
  convert hd using 1
  · exact funext (C.rad_eq p)
  · ring

theorem deriv_psi {t : ℝ} (h : 0 < C.rad p t) (hu : C.rad p t < π) :
    HasDerivAt (C.psi p) (-(factor (C.rad p t) * C.b p t)) t := by
  have hs := (sin_pos_of_pos_of_lt_pi h hu).ne'
  have hd := C.deriv_rad p h hu
  have he : C.psi p =ᶠ[𝓝 t] C.rad p / (fun s => sin (C.rad p s)) := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with s h₀
    rw [psi,sinc_of_ne_zero (show 0 < C.rad p s from h₀).ne',inv_div,Pi.div_apply]
  apply he.hasDerivAt_iff.mpr
  convert hd.div hd.sin hs using 1
  rw [factor,xcot_of_ne h.ne']
  field_simp;ring

private theorem at_pole (t : ℝ) :
    C.n (C.pt t) = 0 ∧ C.j (C.pt t) t = 0 ∧
      HasDerivAt (C.j (C.pt t)) (-1) t ∧ HasDerivAt (fun s => C.rad (C.pt t) s ^ 2) 0 t := by
  have hn := C.sin_sq (C.pt t) t
  simp only [rad,dist_self,sin_zero,C.b_same,sub_self] at hn
  refine ⟨norm_eq_zero.mp (by nlinarith only [hn]),by simp [j,b_same],?_,?_⟩
  · apply ((hasDerivAt_id' t).const_sub t).congr_of_eventuallyEq
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨π,pi_pos,fun s hs => ?_⟩
    rw [dist_comm,Real.dist_eq] at hs
    have he : sinc |t-s| = sinc (t-s) := by
      rcases le_total 0 (t-s) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,sinc_neg]
    rw [j,psi,rad,C.length hs.le,C.b_same,← sinc_times (t-s),← he,
      inv_mul_cancel_left₀ (sinc_pos (abs_nonneg _) hs).ne']
  · have hd : HasDerivAt (fun s => (t-s)^2) 0 t := by
      convert ((hasDerivAt_id' t).const_sub t).pow 2 using 1
      norm_num
    apply hd.congr_of_eventuallyEq
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨π,pi_pos,fun s hs => ?_⟩
    rw [dist_comm,Real.dist_eq] at hs
    change dist (C.pt s) (C.pt t)^2 = (t-s)^2
    rw [C.length hs.le,sq_abs]

/-- First variation of squared distance, scalar second variation, and the
orthogonal part of the transported derivative, including passage through `p`. -/
theorem differential {t : ℝ} (hu : C.rad p t < π) : (
    let h := factor (C.rad p t)
    HasDerivAt (fun s => C.rad p s ^ 2) (-2*C.j p t) t ∧
    HasDerivAt (C.j p) (h*‖C.n p‖^2-1) t ∧
    HasDerivAt (fun s => C.psi p s • C.n p) (-(h*C.b p t) • C.n p) t) := by
  dsimp only
  rcases (show 0 ≤ C.rad p t from dist_nonneg).eq_or_lt with he|h
  · have hp : p = C.pt t := (dist_eq_zero.mp he.symm).symm
    subst p
    obtain ⟨hn,hj,hd,hs⟩ := C.at_pole t
    rw [hj,mul_zero,hn,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_sub,smul_zero]
    refine ⟨hs,hd,?_⟩
    simpa only [smul_zero] using (hasDerivAt_const t (0:V))
  have hp : C.psi p t = C.rad p t / sin (C.rad p t) := by rw [psi,sinc_of_ne_zero h.ne',inv_div]
  have hd := C.deriv_psi p h hu
  refine ⟨?_,?_,hd.smul_const _⟩
  · convert (C.deriv_rad p h hu).pow 2 using 1
    rw [j,hp];norm_num;ring
  · have ha : C.psi p t*C.a p t = xcot (C.rad p t) := by
      rw [hp,← C.cos_rad,xcot_of_ne h.ne'];ring
    have hh := factor_id h.le hu
    rw [C.sin_sq] at hh
    convert hd.mul (C.deriv_b p t) using 1
    · rfl
    · linarith only [ha,hh]

end Differential
end Lemmata.ConstantCurvature.Sphere.Circle
