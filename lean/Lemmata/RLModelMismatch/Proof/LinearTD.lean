module

public import Lemmata.RLModelMismatch.Proof.AffineDrift
public import Lemmata.RLModelMismatch.Proof.ProjectedSample

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Function Filter
open Lemmata.RL.Weights
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {S A : Type*} [Fintype S] (φ : S → H)

export Lemmata.RL (features closest_features)

variable {M : Simulator S A} (C : Uncertainty M) (π : S → A)

def linearUpdate (θ : H) (z : S × S) : H :=
  Exploration.tdError C π (features φ θ) z • φ z.1

/-- Ordinary TD(0) uses the sampled feature, not a projection or a Gram inverse. -/
def linearTD {Ω : Type*} (a : ℕ → ℝ) (θ₀ : H) (X : ℕ → Ω → S × S) : ℕ → Ω → H
  | 0, _ => θ₀
  | n+1, ω =>
    let θ := linearTD a θ₀ X n ω
    θ + a n • linearUpdate φ C π θ (X n ω)

omit [FiniteDimensional ℝ H] in
/-- The updates move only in the orthogonal complement of the feature kernel. -/
theorem linearTD_step {Ω : Type*} (a : ℕ → ℝ) (θ₀ : H) (X : ℕ → Ω → S × S) (ω : Ω) : (
    let θ := fun n => linearTD φ C π a θ₀ X n ω
    θ 0 = θ₀ ∧ ∀ n, θ n - θ₀ ∈ (features φ).kerᗮ ∧
      θ (n+1) = θ n + (a n * Exploration.tdError C π (features φ (θ n)) (X n ω)) • φ (X n ω).1) := by
  intro θ
  have he (n) : θ (n+1) = θ n + (a n * Exploration.tdError C π (features φ (θ n)) (X n ω)) •
      φ (X n ω).1 := by rw [mul_smul]; rfl
  refine ⟨rfl, fun n => ⟨?_,he n⟩⟩
  induction n with
  | zero => simp [θ, linearTD]
  | succ n ih =>
    rw [he, add_sub_right_comm]
    apply Submodule.add_mem _ ih
    apply Submodule.smul_mem
    exact (Submodule.mem_orthogonal' _ _).mpr fun w hw => congrFun (LinearMap.mem_ker.mp hw) _

namespace Exploration
variable (E : Exploration S)

def linearDrift (θ : H) : H :=
  E.pull φ (E.projectedStep C π (features φ).range (features φ θ) - features φ θ)

lemma update_eq_pull (θ : H) (z : S × S) :
    linearUpdate φ C π θ z = E.pull φ
      (E.tdTarget (features φ).range C π (features φ θ) z - features φ θ) := by
  have he : E.pull φ (E.projector (features φ).range (E.impulse z.1)) = φ z.1 := by
    apply ext_inner_right ℝ
    intro w
    rw [E.pull_inner]
    exact (E.projected_impulse (features φ).range z.1).2 (features φ w) ⟨w,rfl⟩
  rw [tdTarget, map_add, E.projector_fixed (features φ).range ⟨θ,rfl⟩, add_sub_cancel_left, map_smul,
    map_smul, he]; rfl

/-- Mean parameter increment as an adjoint applied to the projected residual. -/
theorem linearUpdate_mean (θ : H) :
    ∑ z, E.pairLaw M π z • linearUpdate φ C π θ z = E.linearDrift φ C π θ := by
  simp only [E.update_eq_pull φ C π θ, ← map_smul, ← map_sum, smul_sub,
    Finset.sum_sub_distrib, E.tdTarget_mean, ← Finset.sum_smul, (E.pairLaw_prob (M := M) π).2,
    one_smul, linearDrift]

lemma linear_growth (v : H) : ∃ L : ℝ, 0 ≤ L ∧ ∀ θ z,
    ‖linearUpdate φ C π θ z - E.linearDrift φ C π θ‖ ≤ L * (1 + ‖θ - v‖) := by
  obtain ⟨B,hB,hg⟩ := E.tdTarget_growth (features φ).range C π
  let P := LinearMap.toContinuousLinearMap (E.pull φ)
  let V := LinearMap.toContinuousLinearMap (features φ)
  refine ⟨‖P‖ * (B * (1 + ‖V v‖ + ‖V‖)), by positivity, fun θ z => ?_⟩
  rw [E.update_eq_pull, linearDrift, ← map_sub, sub_sub_sub_cancel_right]
  apply (P.le_opNorm _).trans
  rw [mul_assoc ‖P‖, mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (hg _ i z).trans
  apply mul_le_mul_of_nonneg_left _ hB
  have hv : ‖V θ‖ ≤ ‖V‖ * ‖θ - v‖ + ‖V v‖ := by
    have h := (norm_add_le (V (θ - v)) (V v)).trans (add_le_add (V.le_opNorm _) le_rfl)
    rwa [← map_add, sub_add_cancel] at h
  change 1 + ‖V θ‖ ≤ _
  linarith only [hv, norm_nonneg V, norm_nonneg (θ - v), mul_nonneg (norm_nonneg (V v)) (norm_nonneg (θ-v))]

variable {k : ℝ} {C π φ}

/-- Projected contraction on representable values gives strict negative radial
mean drift on the observable parameter space. -/
theorem linear_drift_bounds (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ x ∈ (features φ).range, ∀ y ∈ (features φ).range,
      E.wNorm (E.projectedStep C π (features φ).range x -
        E.projectedStep C π (features φ).range y) ≤ k * E.wNorm (x-y))
    {v : H} (hv : IsFixedPt (E.projectedStep C π (features φ).range) (features φ v)) :
    ∃ m L : ℝ, 0 < m ∧ ∀ θ, θ - v ∈ (features φ).kerᗮ →
      ⟪θ - v,E.linearDrift φ C π θ⟫ ≤ -m * ‖θ-v‖ ^ 2 ∧
      ‖E.linearDrift φ C π θ‖ ≤ L * ‖θ-v‖ := by
  let B := LinearMap.toContinuousLinearMap (E.design φ)
  let A := LinearMap.toContinuousLinearMap (LinearMap.adjoint (E.design φ))
  obtain ⟨c,hc,hc'⟩ := E.design_lower φ
  refine ⟨(1-k) / c ^ 2, ‖A‖ * ((k + 1) * ‖B‖), div_pos (sub_pos.mpr hk₁) (by positivity),
    fun θ hθ => ?_⟩
  let y := E.scale (E.projectedStep C π (features φ).range (features φ θ) - features φ v)
  let x := B (θ-v)
  have hy : ‖y‖ ≤ k * ‖x‖ := by
    have h := hl (features φ θ) ⟨θ,rfl⟩ (features φ v) ⟨v,rfl⟩
    rw [hv.eq, ← map_sub] at h
    exact h
  have he : E.linearDrift φ C π θ = A (y-x) := by
    have hx : x = E.scale (features φ (θ-v)) := rfl
    unfold y
    rw [hx, map_sub (features φ), ← map_sub E.scale]
    simp only [linearDrift, pull, LinearMap.comp_apply, sub_sub_sub_cancel_right]
    rfl
  rw [he]
  constructor
  · have hi : ⟪θ-v,A (y-x)⟫ = ⟪x,y-x⟫ := LinearMap.adjoint_inner_right (E.design φ) _ _
    rw [hi, inner_sub_right, real_inner_self_eq_norm_sq]
    have hb := (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    have ha : ‖θ-v‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hc' _ hθ) _
    have hd := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1-k) / c ^ 2 by positivity)
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hd
    linarith only [hb, hd]
  · apply (A.le_opNorm _).trans
    rw [mul_assoc ‖A‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le ..).trans
    have hx : ‖x‖ ≤ ‖B‖ * ‖θ - v‖ := B.le_opNorm _
    linarith only [hy,hx,mul_le_mul_of_nonneg_left hx hk]

/-- Only contraction on representable values is needed to get the unique
projected fixed point. -/
theorem restricted_projected_fixed (K : Submodule ℝ (StateValues S))
    (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ x ∈ K, ∀ y ∈ K, E.wNorm (E.projectedStep C π K x - E.projectedStep C π K y) ≤
      k * E.wNorm (x - y)) :
    ∃ u ∈ K, IsFixedPt (E.projectedStep C π K) u ∧
      ∀ w, IsFixedPt (E.projectedStep C π K) w → w = u := by
  obtain ⟨u,hm,hu,hu',_⟩ := E.restricted_limit K (F := E.projectedStep C π K)
    (fun _ => E.project_mem K _) hk hk₁ hl
  exact ⟨u,hm,hu,hu'⟩

/-- Under contraction only on the feature range, control the fixed-point error
by the residual at the projection of the comparator, not by approximation alone. -/
theorem restricted_error (K : Submodule ℝ (StateValues S)) (hk : k < 1)
    (hl : ∀ x ∈ K, ∀ y ∈ K, E.wNorm (E.projectedStep C π K x - E.projectedStep C π K y) ≤
      k * E.wNorm (x - y)) {u : StateValues S} (hu : IsFixedPt (E.projectedStep C π K) u)
    (v : StateValues S) : (
    let z := E.project K v
    let s := E.wNorm (E.projectedStep C π K z - z)
    E.wNorm (u - v) ^ 2 ≤ E.wNorm (v - z) ^ 2 + (s / (1 - k)) ^ 2) := by
  exact E.residual_bound K (F := E.projectedStep C π K) (fun _ => E.project_mem K _) hk hl hu v

end Exploration

namespace Exploration
variable (E : Exploration S) {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [MeasurableSpace S]
  [MeasurableSingletonClass S] {X : ℕ → Ω → S × S} {k : ℝ} {a : ℕ → ℝ} {φ C π}

/-- Ordinary linear TD converges to the parameter closest to the initialization
among all representatives of the projected solution. The features need not
be independent. No inverse Gram matrix enters the update or the assumptions. -/
theorem linearTD_limit (θ₀ : H)
    (hX : RowSampling μ ℱ (fun _ : Unit => E.pairLaw M π) (fun n ω _ => X n ω)) (ha : RobbinsMonro a)
    (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ x ∈ (features φ).range, ∀ y ∈ (features φ).range,
      E.wNorm (E.projectedStep C π (features φ).range x -
        E.projectedStep C π (features φ).range y) ≤ k * E.wNorm (x-y)) :
    ∃ v, IsFixedPt (E.projectedStep C π (features φ).range) (features φ v) ∧
      (∀ w, IsFixedPt (E.projectedStep C π (features φ).range) (features φ w) →
        ‖θ₀-w‖ ^ 2 = ‖θ₀-v‖ ^ 2 + ‖v-w‖ ^ 2) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => linearTD φ C π a θ₀ X n ω) atTop (𝓝 v) ∧
        Tendsto (fun n => features φ (linearTD φ C π a θ₀ X n ω)) atTop (𝓝 (features φ v)) := by
  obtain ⟨u,hu,hf,huniq⟩ := E.restricted_projected_fixed _ hk hk₁ hl
  obtain ⟨v,hv,hm,hmin⟩ := closest_features φ θ₀ u hu
  rw [← hv] at hf
  refine ⟨v,hf,fun w hw => hmin w (huniq _ hw),?_⟩
  have hU (θ : H) (z : S × S) : linearUpdate φ C π θ z ∈ (features φ).kerᗮ := by
    apply Submodule.smul_mem
    exact (Submodule.mem_orthogonal' _ _).mpr fun w hw => congrFun (LinearMap.mem_ker.mp hw) _
  have ht := ae_affine_drift (E.pairLaw_prob π) hX ha (features φ).kerᗮ v θ₀ hm
    (linearUpdate φ C π) (E.linearDrift φ C π) hU (E.linearUpdate_mean φ C π)
    (E.linear_growth φ C π v) (E.linear_drift_bounds hk hk₁ hl hf)
    (linearTD φ C π a θ₀ X) (fun _ => rfl) (fun _ _ => rfl)
  filter_upwards [ht] with ω hω
  exact ⟨hω, ((features φ).continuous_of_finiteDimensional.tendsto v).comp hω⟩

variable [Nonempty S] [Fintype A] {α : ℝ} {b : StateValues S}

/-- Column control yields a direct error bound for the limit of ordinary TD. -/
theorem linearTD_error (φ : S → H) (θ₀ : H) (hα : 0 ≤ α) (hd : E.ColumnBound C π α) (hb : E.RowBounds C π b)
    (hk : α + M.discount * E.wNorm b < 1)
    (hX : RowSampling μ ℱ (fun _ : Unit => E.pairLaw M π) (fun n ω _ => X n ω)) (ha : RobbinsMonro a) : (
    let v := C.policyValue π
    let k := α + M.discount * E.wNorm b
    let δ := M.discount * E.wNorm b * E.wNorm v
    let r := E.wNorm (v - E.project (features φ).range v)
    ∃ θ, IsFixedPt (E.projectedStep C π (features φ).range) (features φ θ) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => linearTD φ C π a θ₀ X n ω) atTop (𝓝 θ)) ∧
      E.wNorm (features φ θ - v) ≤ (k * δ + Real.sqrt (δ ^ 2 + (1 - k ^ 2) * r ^ 2)) / (1 - k ^ 2)) := by
  have hk₀ := add_nonneg hα (mul_nonneg M.discount_nonneg (E.wNorm_nonneg b))
  obtain ⟨θ,hθ,_,ht⟩ := E.linearTD_limit (φ := φ) (C := C) θ₀ hX ha hk₀ hk (fun x _ y _ =>
    (E.project_nonexpansive _ _ _).trans (E.column_lipschitz hα hd hb x y))
  exact ⟨θ,hθ,ht.mono (fun _ h => h.1),
    (mixed_projection_bound hk₀ hk
      (mul_nonneg (mul_nonneg M.discount_nonneg (E.wNorm_nonneg b)) (E.wNorm_nonneg _))
      (E.wNorm_nonneg _) (E.column_projected_error _ hα hd hb hk hθ).1).1⟩

end Exploration
end
end Lemmata.RLModelMismatch
