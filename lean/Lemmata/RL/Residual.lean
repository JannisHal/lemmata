module

public import Lemmata.RL.Weighted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace Lemmata.RL
open Filter
open scoped RealInnerProductSpace Topology
noncomputable section

section Gradient
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Along a parameter line, project the **residual**, not just the Bellman target.
The spaces and vectors here can already be in square-root-weighted coordinates. -/
def projectedResidual (K : ℝ → Submodule ℝ H) (r : ℝ → H) (t : ℝ) : H :=
  (K t).starProjection (r t)

/-- Directional version of the projected residual derivative. `g` moves the fitted vector
with the subspace while holding its current coefficients fixed. Its derivative
contributes the Hessian term. Differentiability of the projected residual and of
the target residual are explicit hypotheses, not consequences of smooth features. -/
theorem residual_loss_derivative (K : ℝ → Submodule ℝ H) (r g : ℝ → H)
    {t : ℝ} {dr dg : H} (hr : HasDerivAt r dr t) (hg : HasDerivAt g dg t)
    (hmem : ∀ s, g s ∈ K s) (hfit : g t = projectedResidual K r t)
    (hu : DifferentiableAt ℝ (projectedResidual K r) t) :
    HasDerivAt (fun s => ‖projectedResidual K r s‖ ^ 2)
      (2 * (⟪dr, g t⟫ + ⟪r t - g t, dg⟫)) t := by
  have hzero : (fun s => ⟪r s - projectedResidual K r s, g s⟫) = fun _ => (0 : ℝ) := by
    funext s
    exact Submodule.starProjection_inner_eq_zero _ _ (hmem s)
  have he := (hr.sub hu.hasDerivAt).inner ℝ hg
  change HasDerivAt (fun s => ⟪r s - projectedResidual K r s, g s⟫) _ t at he
  rw [hzero] at he
  have ha := he.unique (hasDerivAt_const t (0 : ℝ))
  simp only [Pi.sub_apply, hfit, inner_sub_left] at ha
  have hd := hu.hasDerivAt.norm_sq
  rw [hfit, show 2 * (⟪dr, projectedResidual K r t⟫ + ⟪r t - projectedResidual K r t, dg⟫) =
      2 * ⟪projectedResidual K r t, deriv (projectedResidual K r) t⟫ by
        rw [real_inner_comm (deriv (projectedResidual K r) t) (projectedResidual K r t),
          inner_sub_left]; linarith]
  exact hd

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
open ContinuousLinearMap (adjoint)

def gramOp (B : G →L[ℝ] H) : G →L[ℝ] G := (adjoint B).comp B

def fittedWeight (B : G →L[ℝ] H) (r : H) : G := Ring.inverse (gramOp B) (adjoint B r)

/-- The normal equations, orthogonal fit and moment formula for the residual. -/
theorem moment_projection (B : G →L[ℝ] H) (r : H) (h : IsUnit (gramOp B)) : (
    let w := fittedWeight B r
    let u := (LinearMap.range B.toLinearMap).starProjection r
    gramOp B w = adjoint B r ∧ u = B w ∧ ‖u‖ ^ 2 = ⟪adjoint B r, w⟫) := by
  let w := fittedWeight B r
  have hw : gramOp B w = adjoint B r := by
    unfold w fittedWeight
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h, one_apply_eq_self]
  have he : (LinearMap.range B.toLinearMap).starProjection r = B w := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨w, rfl⟩ ?_
    rintro _ ⟨z, rfl⟩
    change ⟪r - B w, B z⟫ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, ← hw]
    change ⟪gramOp B w - gramOp B w, z⟫ = 0
    simp
  refine ⟨hw, he, ?_⟩
  change ‖(LinearMap.range B.toLinearMap).starProjection r‖ ^ 2 = ⟪adjoint B r, w⟫
  rw [he, ← hw, ← real_inner_self_eq_norm_sq]
  exact (ContinuousLinearMap.adjoint_inner_left B w (B w)).symm

/-- Differentiating a projected loss along a smooth parameter line. The feature map is the
Jacobian, multiplied by the square root of the state weights; the last derivative
holds the fitted coefficients fixed. No derivative of the fitted weight is required. -/
theorem feature_loss_derivative (B : ℝ → G →L[ℝ] H) (r : ℝ → H) {t : ℝ} {dr : H}
    (hr : HasDerivAt r dr t) (hB : DifferentiableAt ℝ B t)
    (hgram : ∀ᶠ s in 𝓝 t, IsUnit (gramOp (B s))) : (
    let w := fittedWeight (B t) (r t)
    HasDerivAt (fun s => ‖(LinearMap.range (B s).toLinearMap).starProjection (r s)‖ ^ 2)
      (2 * (⟪dr, B t w⟫ + ⟪r t - B t w, deriv (fun s => B s w) t⟫)) t) := by
  let K := fun s => LinearMap.range (B s).toLinearMap
  let w := fittedWeight (B t) (r t)
  have hu : DifferentiableAt ℝ (projectedResidual K r) t := by
    have ha : DifferentiableAt ℝ (fun s => adjoint (B s)) t := by
      let a : (G →L[ℝ] H) ≃ₗᵢ[ℝ] (H →L[ℝ] G) := adjoint
      exact (a.differentiable (B t)).comp t hB
    have hG : DifferentiableAt ℝ (fun s => gramOp (B s)) t := ha.clm_comp hB
    have hw : DifferentiableAt ℝ (fun s => fittedWeight (B s) (r s)) t :=
      (hG.inverse hgram.self_of_nhds).clm_apply (ha.clm_apply hr.differentiableAt)
    apply (hB.clm_apply hw).congr_of_eventuallyEq
    filter_upwards [hgram] with s hs
    exact (moment_projection (B s) (r s) hs).2.1
  exact residual_loss_derivative K r (fun s => B s w) hr
    (hB.clm_apply (differentiableAt_const w)).hasDerivAt (fun _ => ⟨w, rfl⟩)
    (moment_projection (B t) (r t) hgram.self_of_nhds).2.1.symm hu
end Gradient

end
end Lemmata.RL
