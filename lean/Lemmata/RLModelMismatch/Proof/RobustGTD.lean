module

public import Lemmata.RLModelMismatch.Proof.GTDLimit
public import Lemmata.RLModelMismatch.Proof.LinearTD

@[expose] public section

namespace Lemmata.RLModelMismatch.LinearGTD
open Lemmata.RL MeasureTheory Filter Function
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H S A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype S] {M : Simulator S A} (C : Uncertainty M) (π : S → A) (φ u : S → H)

/-- The derivative of the support restricted to representable values. It may depend on the state.
The hypothesis is global: a change of active linear piece needs a different theorem. -/
def AffineSupport : Prop := ∀ i θ, (C.proxyOffsets (i,π i)).support (features φ θ) = ⟪u i,θ⟫

def sample (M : Simulator S A) (π : S → A) (φ u : S → H) (z : S × S) : Observation H :=
  ⟨M.cost (z.1,π z.1),φ z.1,φ z.1 - M.discount • (φ z.2 + u z.1)⟩

omit [FiniteDimensional ℝ H] in
/-- The discount applies to both the successor and the offset. The coefficient of the
successor in TDC includes the pairing with the current fast parameter. -/
theorem corrected_samples (hu : AffineSupport C π φ u) (z : S × S) (θ w : H) : (
    let o := sample M π φ u z
    let d := Exploration.tdError C π (features φ θ) z
    let m := ⟪φ z.1,w⟫
    let B := M.discount • (φ z.2 + u z.1)
    o.td θ = d ∧ o.fast θ w = (d-m) • φ z.1 ∧
      o.slow false θ w = m • (φ z.1 - B) ∧ o.slow true θ w = d • φ z.1 - m • B) := by
  intro o d m B
  have ht : o.td θ = d := by
    change M.cost (z.1,π z.1) - ⟪φ z.1 - M.discount • (φ z.2 + u z.1),θ⟫ = _
    unfold d Exploration.tdError
    rw [hu,inner_sub_left,real_inner_smul_left,inner_add_left]
    change _ = _ + _ * (⟪u z.1,θ⟫ + ⟪φ z.2,θ⟫) - ⟪φ z.1,θ⟫
    ring
  refine ⟨ht,by rw [Observation.fast,ht];rfl,by simp [o,Observation.slow,m,sample,B],?_⟩
  rw [o.tdc_step,ht]
  change d • φ z.1 - m • (φ z.1 - (φ z.1 - B)) = _
  rw [sub_sub_cancel]

variable (E : Exploration S)

private lemma pull_gram (W : H ≃L[ℝ] H) (hW : gram (E.pairLaw M π) (sample M π φ u) W) (w : H) :
    W w = E.pull φ (features φ w) := by
  apply ext_inner_right ℝ
  intro x
  rw [hW, E.pull_inner,E.scale_inner,Fintype.sum_prod_type,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sum_inner, real_inner_smul_left,sample,Exploration.pairLaw]
  change ∑ j, E.weight i * M.nominal (i,π i) j * (⟪φ i,w⟫ * ⟪φ i,x⟫) = E.weight i * (⟪φ i,w⟫ * ⟪φ i,x⟫)
  rw [← Finset.sum_mul,← Finset.mul_sum,(M.nominal_prob _).2,mul_one]

/-- The moment loss of this sampling law is exactly the squared weighted projected
Bellman residual, not an auxiliary criterion. -/
theorem projected_loss (hu : AffineSupport C π φ u) (W : H ≃L[ℝ] H)
    (hW : gram (E.pairLaw M π) (sample M π φ u) W) (θ : H) : (
    let m := moment (E.pairLaw M π) (sample M π φ u) θ
    let r := E.projectedStep C π (features φ).range (features φ θ) - features φ θ
    m = E.pull φ r ∧ ⟪m,W.symm m⟫ = E.wNorm r ^ 2) := by
  intro m r
  have hm : m = E.pull φ r := by
    change m = E.linearDrift φ C π θ
    rw [← E.linearUpdate_mean]
    apply Finset.sum_congr rfl; intro z _
    simp only [linearUpdate,(corrected_samples C π φ u hu z θ 0).1]; rfl
  have hr : r ∈ (features φ).range := Submodule.sub_mem _ (E.project_mem _ _) ⟨θ,rfl⟩
  obtain ⟨w,hw⟩ := hr
  have he : W.symm m = w := by rw [hm,← hw,← pull_gram π φ u E W hW,W.symm_apply_apply]
  exact ⟨hm,by rw [he,hm,E.pull_inner,hw,real_inner_self_eq_norm_sq]; rfl⟩

variable {Ω : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S × S} {a b : ℕ → ℝ}

/-- Under affine support the two corrected methods converge to the unique projected
solution. The projected Bellman map need not be a contraction, even on the feature range. -/
theorem robust_limit (hu : AffineSupport C π φ u) (D W : H ≃L[ℝ] H)
    (hD : system (E.pairLaw M π) (sample M π φ u) D) (hW : gram (E.pairLaw M π) (sample M π φ u) W)
    (hs : RowSampling μ ℱ (fun _ : Unit => E.pairLaw M π) (fun n ω _ => X n ω)) (hab : TwoScales a b)
    (tdc : Bool) (θ₀ w₀ : H) : (
    let o := sample M π φ u
    let v := D.symm (rhs (E.pairLaw M π) o)
    let q := run o tdc a b θ₀ w₀ X
    (∀ θ, IsFixedPt (E.projectedStep C π (features φ).range) (features φ θ) ↔ θ = v) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n => (q n ω).1) atTop (𝓝 v) ∧
      Tendsto (fun n => (q n ω).2) atTop (𝓝 0)) := by
  intro o v q
  obtain ⟨hz,hl⟩ := joint_limit (E.pairLaw_prob (M := M) π) hs hab o D W hD hW tdc θ₀ w₀
  refine ⟨fun θ => ?_,hl.mono (fun _ h => ⟨h.1,h.2.2⟩)⟩
  rw [← (hz θ).2, (projected_loss C π φ u E hu W hW θ).2,RL.Weights.wNorm,
    sq_eq_zero_iff,norm_eq_zero, map_eq_zero_iff _ E.scale.injective,sub_eq_zero]
  rfl

end
end Lemmata.RLModelMismatch.LinearGTD
