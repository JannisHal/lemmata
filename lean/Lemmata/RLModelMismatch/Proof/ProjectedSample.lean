module

public import Lemmata.RLModelMismatch.Proof.FiniteSampling
public import Lemmata.RLModelMismatch.Proof.Directions
public import Lemmata.RLModelMismatch.Proof.Projected

@[expose] public section

namespace Lemmata.RLModelMismatch.Exploration
open MeasureTheory Function Filter
open scoped Topology Classical RealInnerProductSpace
noncomputable section

variable {S A : Type*} [Fintype S] (E : Exploration S) (K : Submodule ℝ (StateValues S))
  {M : Simulator S A} (C : Uncertainty M) (π : S → A)

def projector : StateValues S →ₗ[ℝ] StateValues S where
  toFun := E.project K
  map_add' := by intros; simp only [project, map_add]
  map_smul' := by intros; simp only [project, map_smul, RingHom.id_apply]

lemma projector_fixed {x : StateValues S} (hx : x ∈ K) : E.projector K x = x := by
  have hy : E.scale x ∈ K.map E.scale.toLinearMap := ⟨x,hx,rfl⟩
  change E.scale.symm ((K.map E.scale.toLinearMap).starProjection (E.scale x)) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hy, LinearEquiv.symm_apply_apply]

def impulse (i : S) : StateValues S := fun s => if i = s then (E.weight i)⁻¹ else 0

/-- The projected impulse represents evaluation in the feature space. -/
theorem projected_impulse (i : S) : E.project K (E.impulse i) ∈ K ∧
    ∀ x ∈ K, ⟪E.scale (E.project K (E.impulse i)), E.scale x⟫ = x i := by
  refine ⟨E.project_mem _ _, fun x hx => ?_⟩
  have he := (K.map E.scale.toLinearMap).starProjection_inner_eq_zero
    (E.scale (E.impulse i)) (E.scale x) ⟨x,hx,rfl⟩
  rw [inner_sub_left, sub_eq_zero] at he
  rw [project, LinearEquiv.apply_symm_apply, ← he, E.scale_inner]
  simp [impulse, ite_mul, mul_ite, ← mul_assoc, (E.pos i).ne']

/-- Sample the state from the positive weights and its successor from the nominal
row of the evaluated action, not the exploration transition kernel. -/
def pairLaw (M : Simulator S A) (π : S → A) (z : S × S) : ℝ :=
  E.weight z.1 * M.nominal (z.1, π z.1) z.2

lemma pairLaw_prob : IsProbabilityRow (E.pairLaw M π) := by
  refine ⟨fun z => mul_nonneg (E.pos _).le ((M.nominal_prob _).1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [pairLaw, ← Finset.mul_sum, (M.nominal_prob _).2, mul_one, E.total]

/-- The robust TD error at one observed transition. -/
def tdError (x : StateValues S) (z : S × S) : ℝ :=
  M.cost (z.1, π z.1) + M.discount * ((C.proxyOffsets (z.1, π z.1)).support x + x z.2) - x z.1

def tdTarget (x : StateValues S) (z : S × S) : StateValues S :=
  E.projector K (x + tdError C π x z • E.impulse z.1)

lemma tdError_mean (x : StateValues S) (i : S) :
    ∑ j, M.nominal (i, π i) j * tdError C π x (i,j) =
      M.bellmanPolicy C.proxyOffsets π x i - x i := by
  let r := M.cost (i, π i) + M.discount * (C.proxyOffsets (i, π i)).support x - x i
  calc
    _ = ∑ j, (M.nominal (i, π i) j * r + M.discount * (M.nominal (i, π i) j * x j)) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [tdError, r]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (M.nominal_prob _).2,
        Simulator.bellmanPolicy, Simulator.bellmanRows_apply, rowDot]
      unfold r; ring

/-- Averaging the one-transition target recovers the *projected* Bellman map. -/
theorem tdTarget_mean (x : StateValues S) :
    ∑ z, E.pairLaw M π z • E.tdTarget K C π x z = E.projectedStep C π K x := by
  have he : ∑ z, E.pairLaw M π z • (tdError C π x z • E.impulse z.1) =
      M.bellmanPolicy C.proxyOffsets π x - x := by
    funext i
    rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Pi.sub_apply, ← tdError_mean C π x i, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul, impulse, ite_true, pairLaw]
      have hp := E.pos i
      field_simp
    · intro s _ hsi
      simp [Finset.sum_apply, impulse, hsi]
    · simp
  simp only [tdTarget, ← map_smul, ← map_sum, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, (E.pairLaw_prob (M := M) π).2, one_smul, he, add_sub_cancel]
  rfl

private lemma tdTarget_bound (z : S × S) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ x, ‖E.tdTarget K C π x z‖ ≤ L * (1 + ‖x‖) := by
  let U := C.proxyOffsets (z.1, π z.1)
  obtain ⟨u,_,hu⟩ := U.compact.exists_isMaxOn U.nonempty continuous_rowL1.continuousOn
  let D := ‖M.cost (z.1, π z.1)‖ + M.discount * (rowL1 u + 1) + 1
  let P := LinearMap.toContinuousLinearMap (E.projector K)
  have hd := M.discount_nonneg
  have hr := rowL1_nonneg u
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨‖P‖ * (1 + D * ‖E.impulse z.1‖), by positivity, fun x => ?_⟩
  have hx : |U.support x| ≤ rowL1 u * ‖x‖ := by
    obtain ⟨v,hv,he⟩ := U.exists_support x
    rw [he]
    exact (abs_rowDot_le _ _).trans (mul_le_mul_of_nonneg_right (hu hv) (norm_nonneg _))
  have he : |tdError C π x z| ≤ D * (1 + ‖x‖) := by
    apply (abs_sub ..).trans
    apply (add_le_add_left (abs_add_le ..) _).trans
    rw [abs_mul, abs_of_nonneg hd]
    have hb (i) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    have hw := (abs_add_le (U.support x) (x z.2)).trans (add_le_add hx (hb _))
    unfold D U at *
    rw [Real.norm_eq_abs]
    linarith only [mul_le_mul_of_nonneg_left hw hd, hb z.1,
      mul_nonneg (abs_nonneg (M.cost (z.1, π z.1))) (norm_nonneg x), hd, mul_nonneg hd hr]
  apply (P.le_opNorm (x + tdError C π x z • E.impulse z.1)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le ..).trans
  rw [norm_smul, Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (E.impulse z.1))]

lemma tdTarget_growth : ∃ L : ℝ, 0 ≤ L ∧ ∀ x i z,
    |E.tdTarget K C π x z i - E.projectedStep C π K x i| ≤ L * (1 + ‖x‖) := by
  choose L hp hL using E.tdTarget_bound K C π
  obtain ⟨B,hB⟩ := (Set.finite_range L).bddAbove
  refine ⟨2 * max 0 B, by positivity, fun x i z => ?_⟩
  have hb (j) : |E.tdTarget K C π x j i| ≤ max 0 B * (1 + ‖x‖) :=
    (norm_le_pi_norm (E.tdTarget K C π x j) i).trans ((hL j x).trans
      (mul_le_mul_of_nonneg_right ((hB ⟨j,rfl⟩).trans (le_max_right ..)) (by positivity)))
  have hm := abs_rowDot_le (E.pairLaw M π) (fun j => E.tdTarget K C π x j i)
  rw [rowL1_eq_one (E.pairLaw_prob π), one_mul] at hm
  have hm' := hm.trans ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ max 0 B * (1 + ‖x‖))).mpr hb)
  rw [← E.tdTarget_mean K C π x, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  apply (abs_sub ..).trans
  rw [rowDot] at hm'
  linarith only [hm', hb z]

def tdOracle : FiniteOracle S (S × S) where
  p := fun _ => E.pairLaw M π
  prob := fun _ => E.pairLaw_prob π
  target := fun x i z => E.tdTarget K C π x z i
  mean := E.projectedStep C π K
  mean_eq := by
    intro x i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (E.tdTarget_mean K C π x) i
  growth := E.tdTarget_growth K C π

variable {Ω : Type*} (a : ℕ → ℝ) (x₀ : StateValues S) (X : ℕ → Ω → S × S)

/-- Use a single state-successor pair at each time for the entire update. -/
def tdRun : ℕ → Ω → StateValues S :=
  (E.tdOracle K C π).run a x₀ (fun n ω _ => X n ω)

/-- Every iterate stays in the feature space. The actual recursion there is one
scalar TD error times the representer of evaluation at the sampled state. -/
theorem tdRun_step (hx : x₀ ∈ K) (ω : Ω) : (
    let x := fun n => E.tdRun K C π a x₀ X n ω
    x 0 = x₀ ∧ ∀ n, x n ∈ K ∧ x (n+1) = x n +
      (a n * tdError C π (x n) (X n ω)) • E.project K (E.impulse (X n ω).1)) := by
  intro x
  have he (n) : x (n+1) = (1 - a n) • x n + a n • E.tdTarget K C π (x n) (X n ω) := by
    funext i
    simp only [x, tdRun, FiniteOracle.run, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hm (n) : x n ∈ K := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [he]
      exact K.add_mem (K.smul_mem _ ih) (K.smul_mem _ (E.project_mem K _))
  refine ⟨rfl, fun n => ⟨hm n, ?_⟩⟩
  rw [he, tdTarget, map_add, E.projector_fixed K (hm n), map_smul,
    sub_smul, one_smul, smul_add, ← mul_smul]
  change _ = _ + _ • E.projector K _
  abel

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} [MeasurableSpace S] [MeasurableSingletonClass S] {X a}

/-- Projected TD in value coordinates under an arbitrary weighted contraction.
Sampling is one fresh transition with the specified conditional pair law. -/
theorem tdRun_limit
    (hX : RowSampling μ ℱ (fun _ : Unit => E.pairLaw M π) (fun n ω _ => X n ω))
    (ha : RobbinsMonro a) {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ x y, E.wNorm (E.projectedStep C π K x - E.projectedStep C π K y) ≤
      k * E.wNorm (x - y)) :
    ∃ v ∈ K, IsFixedPt (E.projectedStep C π K) v ∧ (∀ w, IsFixedPt (E.projectedStep C π K) w → w = v) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => E.tdRun K C π a x₀ X n ω) atTop (𝓝 v) := by
  obtain ⟨v,hv,hu,_⟩ := E.weighted_iteration _ hk hk₁ hl
  refine ⟨v, hv.eq ▸ E.project_mem K (M.bellmanPolicy C.proxyOffsets π v), hv, hu, ?_⟩
  have hs : RowSampling μ ℱ (E.tdOracle K C π).p (fun n ω _ => X n ω) :=
    ⟨fun n _ => hX.observed n (), fun n _ j => hX.law n () j⟩
  apply (E.tdOracle K C π).ae_run_limit_equiv a x₀ hs E.scale.toContinuousLinearEquiv ha v hk hk₁
  intro x
  have h := hl x v
  rw [hv.eq] at h
  exact h

variable [Nonempty S] [Fintype A] {C π} {α : ℝ} {b : StateValues S}

/-- Sampled extension of the projected error bound: the almost-sure limit meets
both the squared approximation estimate and the direct error estimate. -/
theorem sampled_projected_error (hα : 0 ≤ α) (hd : E.ColumnBound C π α) (hb : E.RowBounds C π b)
    (hk : α + M.discount * E.wNorm b < 1)
    (hX : RowSampling μ ℱ (fun _ : Unit => E.pairLaw M π) (fun n ω _ => X n ω))
    (ha : RobbinsMonro a) : (
    let v := C.policyValue π
    let k := α + M.discount * E.wNorm b
    let δ := M.discount * E.wNorm b * E.wNorm v
    let r := E.wNorm (v - E.project K v)
    ∃ u ∈ K, IsFixedPt (E.projectedStep C π K) u ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => E.tdRun K C π a x₀ X n ω) atTop (𝓝 u)) ∧
      E.wNorm (u - v) ^ 2 ≤ (k * E.wNorm (u - v) + δ) ^ 2 + r ^ 2 ∧
      E.wNorm (u - v) ≤ (δ + r) / (1 - k)) := by
  obtain ⟨u,hu,hf,_,ht⟩ := E.tdRun_limit K C π x₀ hX ha
    (add_nonneg hα (mul_nonneg M.discount_nonneg (E.wNorm_nonneg _))) hk
    (fun x y => (E.project_nonexpansive K _ _).trans (E.column_lipschitz hα hd hb x y))
  exact ⟨u,hu,hf,ht,E.column_projected_error K hα hd hb hk hf⟩

end
end Lemmata.RLModelMismatch.Exploration
