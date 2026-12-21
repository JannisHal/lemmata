module

public import Lemmata.RLModelMismatch.Proof.GradientLimit
public import Lemmata.RLModelMismatch.Proof.LinearTD

@[expose] public section

namespace Lemmata.RLModelMismatch.NonlinearGTD
open Lemmata.RL MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H S A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype S]
  {M : Simulator S A} (U : Uncertainty M) (π : S → A) (v : H → StateValues S)
  (φ u : H → S → H) (D : H → S → H →L[ℝ] H) (E : Exploration S)

/-- Use the full discounted error, successor and support derivatives, and the Hessian
of the current value. The Taylor hypotheses are on these actual samples. -/
def sample (θ : H) (z : S × S) : Observation H where
  d := Exploration.tdError U π (v θ) z
  φ := φ θ z.1
  B := M.discount • (φ θ z.2 + u θ z.1)
  Hess := D θ z.1

/-- Both increments use a common pair and one error, with the same discount on the
offset and on the sampled successor. -/
theorem samples (θ w : H) (z : S × S) : (
    let o := sample U π v φ u D θ z
    let d := Exploration.tdError U π (v θ) z
    let m := ⟪φ θ z.1,w⟫
    let B := M.discount • (φ θ z.2 + u θ z.1)
    let h := (d-m) • D θ z.1 w
    o.fast w = (d-m) • φ θ z.1 ∧ o.slow false w = m • (φ θ z.1-B) - h ∧
      o.slow true w = d • φ θ z.1 - m • B - h) := ⟨rfl,rfl,rfl⟩

def residual (θ : H) := M.bellmanPolicy U.proxyOffsets π (v θ) - v θ

def projection (E : Exploration S) (θ : H) :=
  E.project (features (φ θ)).range (residual U π v θ)

lemma projection_mem (θ : H) : ∃ w, features (φ θ) w = projection U π v φ E θ :=
  E.project_mem (features (φ θ)).range (residual U π v θ)

def weight (θ : H) : H := (projection_mem U π v φ E θ).choose

lemma represented (θ : H) : features (φ θ) (weight U π v φ E θ) = projection U π v φ E θ :=
  (projection_mem U π v φ E θ).choose_spec

/-- The state-space projection supplies a moving fast fit. The sample-law quadratic
objective is precisely the squared weighted norm of the projected Bellman residual. -/
theorem projection_fit (θ : H) : (
    let s := sample U π v φ u D
    let p := E.pairLaw M π
    let w := weight U π v φ E
    drift p s θ (w θ) = 0 ∧ objective p s w θ = E.wNorm (projection U π v φ E θ)^2) := by
  intro s p w
  let r := residual U π v θ
  let g := projection U π v φ E θ
  have hw (i) : ⟪φ θ i,w θ⟫ = g i := congrFun (represented U π v φ E θ) i
  constructor
  · apply ext_inner_right ℝ
    intro a
    have ho : ⟪E.scale (r-g),E.scale (features (φ θ) a)⟫ = 0 := by
      rw [map_sub]
      unfold g projection RL.Weights.project
      rw [LinearEquiv.apply_symm_apply]
      exact Submodule.starProjection_inner_eq_zero _ _ ⟨_,⟨a,rfl⟩,rfl⟩
    rw [inner_zero_left,← ho,E.scale_inner,drift,Fintype.sum_prod_type,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    have he : ∑ j, M.nominal (i,π i) j * (Exploration.tdError U π (v θ) (i,j) - g i) = (r-g) i := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Exploration.tdError_mean,
        (M.nominal_prob _).2,one_mul]; rfl
    simp only [sum_inner,real_inner_smul_left,s,Observation.fast,Observation.residual,sample,hw,p,
      Exploration.pairLaw]
    rw [← he,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    change _ = _ * (_ * ⟪φ θ i,a⟫)
    ring
  · rw [objective,quadratic,Fintype.sum_prod_type,E.wNorm_sq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [p,Exploration.pairLaw,s,sample,hw,← Finset.sum_mul,← Finset.mul_sum,
      (M.nominal_prob _).2,mul_one]; rfl

variable {C : Set H} {Γ : H → H} {L m : ℝ} {Ω : Type*} [MeasurableSpace S]
  [MeasurableSingletonClass S] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S × S} {a b : ℕ → ℝ}

/-- A projected two-timescale replacement for nonlinear robust GTD2 and TDC. The
limiting set consists of zeros of the right projected fitted field, not stable equilibria. -/
theorem robust_limit [FiniteDimensional ℝ H]
    (hr : Regular C (E.pairLaw M π) (sample U π v φ u D) L m)
    (hC : IsCompact C) (hcv : Convex ℝ C) (hΓ : NearestMap C Γ)
    (hs : RowSampling μ ℱ (fun _ : Unit => E.pairLaw M π) (fun n ω _ => X n ω))
    (hab : TwoScales a b) (hc : Summable fun n => a n^2/b n) (tdc : Bool)
    {θ₀ : H} (hθ : θ₀ ∈ C) (w₀ : H) : (
    let p := E.pairLaw M π
    let s := sample U π v φ u D
    let w := weight U π v φ E
    let q := run Γ s tdc a b θ₀ w₀ X
    let Z := {x ∈ C | Tendsto (projectedQuotient Γ x (field p s w x)) (𝓝[>] 0) (𝓝 0)}
    ∀ᵐ ω ∂μ, Tendsto (fun n => (q n ω).2-w (q n ω).1) atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∃ z ∈ Z, ‖(q n ω).1-z‖ < ε) ∧
      (Z.Finite → ∃ z ∈ Z, Tendsto (fun n => (q n ω).1) atTop (𝓝 z) ∧
        Tendsto (fun n => (q n ω).2) atTop (𝓝 (w z)))) := by
  intro p s w q Z
  have hf : Fitted C p s w := fun x _ => (projection_fit U π v φ u D E x).1
  have he : Z = stationary C p s w := by
    ext x; exact and_congr_right (fun hx => projected_stationary hcv hΓ hx _)
  rw [he]
  filter_upwards [hr.limit (E.pairLaw_prob π) hf hC hcv hΓ hs hab hc tdc hθ w₀] with ω hw
  exact ⟨hw.1,hw.2.2⟩

end
end Lemmata.RLModelMismatch.NonlinearGTD
