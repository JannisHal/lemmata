module

public import Lemmata.RLModelMismatch.Proof.Weighted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace Lemmata.RLModelMismatch
open Filter
open scoped RealInnerProductSpace Topology
noncomputable section

section Gradient
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Along a parameter line, project the **residual**, not just the Bellman target.
The spaces and vectors here can already be in square-root-weighted coordinates. -/
def projectedResidual (K : ℝ → Submodule ℝ H) (r : ℝ → H) (t : ℝ) : H :=
  (K t).starProjection (r t)

/-- Directional version of the corrected Lemma 4.5. `g` moves the fitted vector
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

/-- The normal equations, orthogonal fit and moment formula (120) for the residual. -/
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

/-- Corrected Lemma 4.5 along any smooth parameter line. The feature map is the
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

/-- At a differentiability point every active row gives the same derivative.
This does not infer differentiability from continuity of the support. -/
theorem RowSet.active_derivative {S : Type*} [Fintype S] (U : RowSet S)
    (v : ℝ → StateValues S) (dv : StateValues S) {t d : ℝ}
    (hv : ∀ i, HasDerivAt (fun s => v s i) (dv i) t)
    (hs : HasDerivAt (fun s => U.support (v s)) d t) {p : StateValues S}
    (hp : p ∈ U.carrier) (he : U.support (v t) = rowDot p (v t)) : d = rowDot p dv := by
  have hd : HasDerivAt (fun s => rowDot p (v s)) (rowDot p dv) t :=
    HasDerivAt.fun_sum fun i _ => (hv i).const_mul (p i)
  have hm : IsLocalMin (fun s => U.support (v s) - rowDot p (v s)) t := by
    apply Eventually.of_forall
    intro s
    simp only [he, sub_self]
    exact sub_nonneg.mpr (U.dot_le_support (v s) hp)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hs.sub hd))

namespace NonlinearExample
/-- With common feasible offsets `(u,-u)`, `|u| ≤ 1/2`, and a uniform nominal row,
the support on the value vector `(t,0)` equals `max t 0`. -/
theorem kink_support (t : ℝ) : IsGreatest
    ((fun u : ℝ => (1/2 + u) * t) '' Set.Icc (-(1/2)) (1/2)) (max t 0) := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h]
    refine ⟨⟨-(1/2), ⟨le_rfl, by norm_num⟩, by ring⟩, ?_⟩
    rintro _ ⟨u, ⟨hu, _⟩, rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h
  · rw [max_eq_left h]
    refine ⟨⟨1/2, ⟨by norm_num, le_rfl⟩, by ring⟩, ?_⟩
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
    exact mul_le_of_le_one_left h (by linarith)

def kinkLoss (d t : ℝ) : ℝ := (t - 1 - d * max t 0)^2 / 2

/-- Linear features and nonsingular Gram matrix do not force differentiability,
even for the corrected loss. The one-sided derivatives are -1 and d-1. -/
theorem kink {d : ℝ} (hd : 0 < d) : ¬DifferentiableAt ℝ (kinkLoss d) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hl : HasDerivWithinAt (kinkLoss d) (-1) (Set.Iic 0) 0 := by
    have he := (((ht.sub_const 1).pow 2).div_const 2)
    norm_num at he
    apply he.hasDerivWithinAt.congr_of_mem _ (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl)
    intro t h
    simp [kinkLoss, max_eq_right (Set.mem_Iic.mp h)]
  have hr : HasDerivWithinAt (kinkLoss d) (d-1) (Set.Ici 0) 0 := by
    have he := ((((ht.sub_const 1).sub (ht.const_mul d)).pow 2).div_const 2)
    norm_num at he
    convert he.hasDerivWithinAt.congr_of_mem (f₁ := kinkLoss d) (s := Set.Ici 0)
      (fun t h => by simp [kinkLoss, max_eq_left (Set.mem_Ici.mp h)]) (by exact le_rfl) using 1
    ring
  intro h
  have ha := hl.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hb := hr.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [h.derivWithin (uniqueDiffWithinAt_Iic 0)] at ha
  rw [h.derivWithin (uniqueDiffWithinAt_Ici 0)] at hb
  linarith

end NonlinearExample
end
end Lemmata.RLModelMismatch
