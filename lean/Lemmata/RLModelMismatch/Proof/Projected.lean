module

public import Lemmata.RLModelMismatch.Proof.Columns

@[expose] public section

namespace Lemmata.RLModelMismatch.Exploration

open Function Filter
open scoped Topology
noncomputable section

variable {S A : Type*} [Fintype S] (E : Exploration S)

/-- Contraction in weighted coordinates gives a unique fixed point and convergence
in the original finite-dimensional topology, not merely in a formal seminorm. -/
theorem weighted_iteration (F : StateValues S → StateValues S) {k : ℝ}
    (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ v w, E.wNorm (F v - F w) ≤ k * E.wNorm (v - w)) :
    ∃ v, IsFixedPt F v ∧ (∀ w, IsFixedPt F w → w = v) ∧
      ∀ x, Tendsto (fun n => F^[n] x) atTop (𝓝 v) := by
  let G := fun x => E.scale (F (E.scale.symm x))
  have hg : ContractingWith (⟨k, hk⟩ : NNReal) G := by
    refine ⟨hk₁, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖E.scale _ - E.scale _‖ ≤ k * ‖x - y‖
    simpa only [wNorm, map_sub, LinearEquiv.apply_symm_apply] using hl (E.scale.symm x) (E.scale.symm y)
  let z := hg.fixedPoint G
  have hz : G z = z := hg.fixedPoint_isFixedPt
  refine ⟨E.scale.symm z, ?_, ?_, ?_⟩
  · apply E.scale.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hz
  · intro w hw
    have hw' : IsFixedPt G (E.scale w) := by
      simp only [IsFixedPt, G, LinearEquiv.symm_apply_apply, hw.eq]
    rw [← show E.scale w = z from hg.fixedPoint_unique hw', LinearEquiv.symm_apply_apply]
  · intro x
    have hc : Continuous E.scale.symm := E.scale.symm.toLinearMap.continuous_of_finiteDimensional
    have ht := (hc.tendsto z).comp (hg.tendsto_iterate_fixedPoint (E.scale x))
    have he : ∀ n : ℕ, E.scale.symm (G^[n] (E.scale x)) = F^[n] x := by
      intro n
      induction n with
      | zero => exact E.scale.symm_apply_apply _
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ← ih]
        exact E.scale.symm_apply_apply _
    simpa only [Function.comp_def, he] using ht

variable {M : Simulator S A} (C : Uncertainty M) (π : S → A)

variable [Nonempty S]

/-- The policy-specific discrepancy vector and the maximum used in the paper. -/
def rowErrors (i : S) : ℝ :=
  E.discrepancy (C.trueOffsets (i, π i)) (C.proxyOffsets (i, π i))

def maxError : ℝ := Finset.univ.sup' Finset.univ_nonempty (E.rowErrors C π)

lemma rowErrors_nonneg (i : S) : 0 ≤ E.rowErrors C π i := by
  obtain ⟨y, hy⟩ := (C.proxyOffsets (i, π i)).nonempty
  obtain ⟨x, _, h⟩ := (E.discrepancy_le_iff (C.trueOffsets (i, π i)) (C.proxyOffsets (i, π i))
    (E.rowErrors C π i)).mp le_rfl y hy
  exact le_trans (div_nonneg (E.wNorm_nonneg _) E.minWeight_pos.le) h

/-- Root-mean-square mismatch never exceeds the worst row mismatch. -/
theorem rms_le_max : E.wNorm (E.rowErrors C π) ≤ E.maxError C π := by
  have h : ∀ i, E.rowErrors C π i ≤ E.maxError C π :=
    fun i => Finset.le_sup' _ (Finset.mem_univ i)
  obtain ⟨i⟩ := (inferInstance : Nonempty S)
  have hm := (E.rowErrors_nonneg C π i).trans (h i)
  apply le_trans _ (E.wNorm_const hm).le
  exact E.wNorm_mono fun j => by rw [abs_of_nonneg (E.rowErrors_nonneg C π j)]; exact h j

variable {C π} {α : ℝ} {b : StateValues S}

/-- Theorem 4.3 with the sum of the two moduli and the weighted RMS row bound. -/
theorem weighted_bellman_lipschitz (ha : 0 ≤ α) (hd : E.Dominates C π α)
    (hb : E.RowBounds C π b) (v w : StateValues S) :
    E.wNorm (M.bellmanPolicy C.proxyOffsets π v - M.bellmanPolicy C.proxyOffsets π w) ≤
      (α + M.discount * E.wNorm b) * E.wNorm (v - w) :=
  E.column_lipschitz ha (E.columns_of_domination ha hd) hb v w

/-- Weighted target error at a common input. -/
theorem weighted_target_error (hb : E.RowBounds C π b) (v : StateValues S) :
    E.wNorm (M.bellmanPolicy C.proxyOffsets π v - M.bellmanPolicy C.trueOffsets π v) ≤
      M.discount * E.wNorm b * E.wNorm v := by
  have h := mul_nonneg M.discount_nonneg (E.wNorm_nonneg v)
  rw [mul_right_comm, ← E.wNorm_smul h]
  apply E.wNorm_mono
  intro i
  let a := (i, π i)
  obtain ⟨hl, hu⟩ := E.weighted_support_gap _ _ (C.true_subset_proxy a) (hb i) v
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Simulator.bellmanPolicy,
    Simulator.bellmanRows_apply]
  change |M.cost a + M.discount * (rowDot (M.nominal a) v + (C.proxyOffsets a).support v) -
    (M.cost a + M.discount * (rowDot (M.nominal a) v + (C.trueOffsets a).support v))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu M.discount_nonneg,
    mul_nonneg M.discount_nonneg hl, h]

/-- The paper's smallness test suffices for the improved modulus. -/
theorem paper_modulus {B d : ℝ} (ha : 0 ≤ α) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (h : α ^ 2 + d ^ 2 * B ^ 2 < 1 / 2) :
    α + d * B ≤ Real.sqrt (2 * (α ^ 2 + d ^ 2 * B ^ 2)) ∧
    Real.sqrt (2 * (α ^ 2 + d ^ 2 * B ^ 2)) < 1 := by
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (α - d * B)]
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

variable (C π)

/-- The projected step is a deterministic fixed-policy evaluation, not a sampled LSTD update. -/
def projectedStep (K : Submodule ℝ (StateValues S)) (v : StateValues S) : StateValues S :=
  E.project K (M.bellmanPolicy C.proxyOffsets π v)

variable {C π}

/-- The projected equation has a unique solution in the feature space, reached from any start. -/
theorem projected_iteration (K : Submodule ℝ (StateValues S)) (ha : 0 ≤ α)
    (hd : E.Dominates C π α) (hb : E.RowBounds C π b) (hk : α + M.discount * E.wNorm b < 1) :
    ∃ v ∈ K, IsFixedPt (E.projectedStep C π K) v ∧
      (∀ w, IsFixedPt (E.projectedStep C π K) w → w = v) ∧
      ∀ x, Tendsto (fun n => (E.projectedStep C π K)^[n] x) atTop (𝓝 v) := by
  obtain ⟨v, hv, hu, ht⟩ := E.weighted_iteration (E.projectedStep C π K)
    (add_nonneg ha (mul_nonneg M.discount_nonneg (E.wNorm_nonneg b))) hk
    (fun x y => (E.project_nonexpansive K _ _).trans (E.weighted_bellman_lipschitz ha hd hb x y))
  exact ⟨v, hv.eq ▸ E.project_mem K (M.bellmanPolicy C.proxyOffsets π v), hv, hu, ht⟩

variable [Fintype A]

/-- The projection residual is orthogonal to the projected target error. The column
condition alone suffices for both the squared and direct error bounds. -/
theorem column_projected_error (K : Submodule ℝ (StateValues S)) (ha : 0 ≤ α)
    (hd : E.ColumnBound C π α) (hb : E.RowBounds C π b) (hk : α + M.discount * E.wNorm b < 1)
    {u : StateValues S} (hu : IsFixedPt (E.projectedStep C π K) u) : (
    let v := C.policyValue π
    let k := α + M.discount * E.wNorm b
    let δ := M.discount * E.wNorm b * E.wNorm v
    let r := E.wNorm (v - E.project K v)
    E.wNorm (u - v) ^ 2 ≤ (k * E.wNorm (u - v) + δ) ^ 2 + r ^ 2 ∧
    E.wNorm (u - v) ≤ (δ + r) / (1 - k)) := by
  let v := C.policyValue π
  let T := M.bellmanPolicy C.proxyOffsets π
  let k := α + M.discount * E.wNorm b
  let δ := M.discount * E.wNorm b * E.wNorm v
  have ht : E.wNorm (T u - v) ≤ k * E.wNorm (u - v) + δ := by
    rw [← sub_add_sub_cancel (T u) (T v) v]
    apply (E.wNorm_add_le _ _).trans
    refine add_le_add (E.column_lipschitz ha hd hb u v) ?_
    have h := E.weighted_target_error hb v
    rw [show M.bellmanPolicy C.trueOffsets π v = v from (C.policyValue_fixed π).eq] at h
    exact h
  have he : E.project K (T u) = u := hu.eq
  constructor
  · have hs := E.projection_loss_split K v (T u)
    have hn : E.wNorm (E.project K (T u - v)) ≤ k * E.wNorm (u - v) + δ := by
      apply le_trans _ ht
      rw [wNorm, project, LinearEquiv.apply_symm_apply]
      exact Submodule.norm_starProjection_apply_le _ _
    rw [he, show E.wNorm (v - u) = E.wNorm (u - v) by
      rw [← neg_sub u v, wNorm, map_neg, norm_neg, wNorm]] at hs
    change E.wNorm (u - v) ^ 2 ≤ _
    rw [hs]
    exact add_le_add (pow_le_pow_left₀ (E.wNorm_nonneg _) hn 2) le_rfl
  · change E.wNorm (u - v) ≤ (δ + E.wNorm (v - E.project K v)) / (1 - k)
    have h := (E.project_nonexpansive K (T u) v).trans ht
    rw [he] at h
    have hr := E.wNorm_add_le (u - E.project K v) (E.project K v - v)
    rw [sub_add_sub_cancel, show E.wNorm (E.project K v - v) = E.wNorm (v - E.project K v) by
      rw [← neg_sub v (E.project K v), wNorm, map_neg, norm_neg, wNorm]] at hr
    rw [le_div_iff₀ (sub_pos.mpr hk)]
    linarith only [hr, h]

/-- Solving the squared projection estimate preserves the square-root denominator
on the approximation term even in the presence of mismatch. -/
theorem mixed_projection_bound {k e δ r : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (he : e ^ 2 ≤ (k * e + δ) ^ 2 + r ^ 2) : (
    let t := (k * δ + Real.sqrt (δ ^ 2 + (1 - k ^ 2) * r ^ 2)) / (1 - k ^ 2)
    e ≤ t ∧ t ≤ δ / (1 - k) + r / Real.sqrt (1 - k ^ 2)) := by
  have hp : 0 < 1 - k ^ 2 := by nlinarith
  have hs : ((1 - k ^ 2) * e - k * δ) ^ 2 ≤ δ ^ 2 + (1 - k ^ 2) * r ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left he hp.le]
  have hb : (1 - k ^ 2) * e - k * δ ≤ Real.sqrt (δ ^ 2 + (1 - k ^ 2) * r ^ 2) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hs)
  dsimp only
  constructor
  · rw [le_div_iff₀ hp]; linarith only [hb]
  · rw [div_le_iff₀ hp, add_mul, show δ / (1 - k) * (1 - k ^ 2) = δ * (1 + k) by
      rw [show 1 - k ^ 2 = (1 - k) * (1 + k) by ring, ← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hk₁).ne'],
      show r / Real.sqrt (1 - k ^ 2) * (1 - k ^ 2) = r * Real.sqrt (1 - k ^ 2) by
        rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hp).ne',
          mul_assoc, ← sq, Real.sq_sqrt hp.le]]
    have h : Real.sqrt (δ ^ 2 + (1 - k ^ 2) * r ^ 2) ≤ δ + Real.sqrt (1 - k ^ 2) * r := by
      rw [Real.sqrt_le_iff, add_sq, mul_pow, Real.sq_sqrt hp.le]
      exact ⟨by positivity, by linarith only [mul_nonneg hδ (mul_nonneg (Real.sqrt_nonneg (1 - k ^ 2)) hr)]⟩
    linarith only [h]

/-- Corollary 4.4 under selected-row domination, retaining the squared estimate. -/
theorem projected_error (K : Submodule ℝ (StateValues S)) (ha : 0 ≤ α)
    (hd : E.Dominates C π α) (hb : E.RowBounds C π b) (hk : α + M.discount * E.wNorm b < 1)
    {u : StateValues S} (hu : IsFixedPt (E.projectedStep C π K) u) : (
    let v := C.policyValue π
    let k := α + M.discount * E.wNorm b
    let δ := M.discount * E.wNorm b * E.wNorm v
    let r := E.wNorm (v - E.project K v)
    E.wNorm (u - v) ^ 2 ≤ (k * E.wNorm (u - v) + δ) ^ 2 + r ^ 2 ∧
    E.wNorm (u - v) ≤ (δ + r) / (1 - k)) :=
  E.column_projected_error K ha (E.columns_of_domination ha hd) hb hk hu

/-- Specialization to the paper's maximum discrepancy and original denominator. -/
theorem paper_projected_error (K : Submodule ℝ (StateValues S)) (ha : 0 ≤ α)
    (hd : E.Dominates C π α)
    (hsmall : α ^ 2 + M.discount ^ 2 * E.maxError C π ^ 2 < 1 / 2)
    {u : StateValues S} (hu : IsFixedPt (E.projectedStep C π K) u) : (
    let v := C.policyValue π
    let B := E.maxError C π
    E.wNorm (u - v) ≤ (M.discount * B * E.wNorm v + E.wNorm (v - E.project K v)) /
      (1 - Real.sqrt (2 * (α ^ 2 + M.discount ^ 2 * B ^ 2)))) := by
  have hB := (E.wNorm_nonneg _).trans (E.rms_le_max C π)
  obtain ⟨hk, hκ⟩ := paper_modulus ha M.discount_nonneg hB hsmall
  have hconst : E.RowBounds C π (fun _ => E.maxError C π) := fun i =>
    Finset.le_sup' (E.rowErrors C π) (Finset.mem_univ i)
  have h := (E.projected_error K ha hd hconst (by rw [E.wNorm_const hB]; exact hk.trans_lt hκ) hu).2
  rw [E.wNorm_const hB] at h
  apply h.trans
  apply div_le_div_of_nonneg_left _ (sub_pos.mpr hκ) (sub_le_sub_left hk 1)
  exact add_nonneg (mul_nonneg (mul_nonneg M.discount_nonneg hB) (E.wNorm_nonneg _))
    (E.wNorm_nonneg _)

/-- Exact uncertainty: orthogonality improves 1/(1-α) to 1/√(1-α²). -/
theorem exact_projection_error (K : Submodule ℝ (StateValues S)) (ha : 0 ≤ α) (ha₁ : α < 1)
    (hd : E.Dominates C π α) (hb : E.RowBounds C π 0)
    {u : StateValues S} (hu : IsFixedPt (E.projectedStep C π K) u) : (
    let v := C.policyValue π
    E.wNorm (u - v) ≤ E.wNorm (v - E.project K v) / Real.sqrt (1 - α ^ 2)) := by
  have h₀ : E.wNorm 0 = 0 := by simp [wNorm]
  have h := (E.projected_error K ha hd hb (by simpa only [h₀, mul_zero, add_zero]) hu).1
  simp only [h₀, mul_zero, zero_mul, add_zero] at h
  have hp : 0 < 1 - α ^ 2 := by nlinarith
  dsimp only
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hp),
    ← sq_le_sq₀ (mul_nonneg (E.wNorm_nonneg _) (Real.sqrt_nonneg _)) (E.wNorm_nonneg _),
    mul_pow, Real.sq_sqrt hp.le]
  nlinarith only [h]

end
end Lemmata.RLModelMismatch.Exploration
