module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A deterministic bound on the realized sum of squares suffices, even if a
square-summable envelope indexed by global time is unavailable. -/
theorem centered_square_limit (ℱ : Filtration ℕ mΩ) (z : ℕ → Ω → ℝ)
    (hm : ∀ n, StronglyMeasurable[ℱ (n+1)] (z n))
    (hz : ∀ n, μ[z n | ℱ n] =ᵐ[μ] 0) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ n ω, ∑ i ∈ Finset.range n, z i ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => ∑ i ∈ Finset.range n, z i ω) atTop (𝓝 l) := by
  have hb (n ω) : |z n ω| ≤ Real.sqrt C := by
    rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hC]
    exact le_trans (Finset.single_le_sum (f := fun i => z i ω ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.self_mem_range_succ n)) (hs (n+1) ω)
  let M := fun n => ∑ i ∈ Finset.range n, z i
  let B := fun n => ∑ _i ∈ Finset.range n, Real.sqrt C
  have had : StronglyAdapted ℱ M := fun n => Finset.stronglyMeasurable_sum _ fun i hi =>
    (hm i).mono (ℱ.mono (Finset.mem_range.mp hi))
  have hM (n ω) : ‖M n ω‖ ≤ B n := by
    simp only [M, B, Finset.sum_apply]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; apply hb)
  have hI (n) : Integrable (M n) μ := Integrable.of_bound
    ((had n).mono (ℱ.le n)).aestronglyMeasurable (B n) (Eventually.of_forall (hM n))
  have hM₂ (n) : Integrable (fun ω => M n ω ^ 2) μ := by
    refine Integrable.of_bound (((had n).mono (ℱ.le n)).pow 2).aestronglyMeasurable (B n ^ 2) ?_
    exact Eventually.of_forall fun ω => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM n ω) _
  have hz₂ (n) : Integrable (fun ω => z n ω ^ 2) μ := by
    refine Integrable.of_bound (((hm n).mono (ℱ.le _)).pow 2).aestronglyMeasurable (Real.sqrt C ^ 2) ?_
    exact Eventually.of_forall fun ω => by
      rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb n ω) _
  have hnext (n) : M (n+1) = M n + z n := Finset.sum_range_succ ..
  have hmart : Martingale M ℱ μ := by
    apply martingale_of_condExp_sub_eq_zero_nat had hI
    intro n
    rw [hnext, add_sub_cancel_left]
    exact hz n
  have hvar (n) : (∫ ω, M n ω ^ 2 ∂μ) = ∑ i ∈ Finset.range n, ∫ ω, z i ω ^ 2 ∂μ := by
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have hi : Integrable (z n) μ := by
        refine Integrable.of_bound ((hm n).mono (ℱ.le _)).aestronglyMeasurable (Real.sqrt C) ?_
        exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; apply hb
      have hp : Integrable (M n * z n) μ := by
        apply Integrable.of_bound ((hI n).aestronglyMeasurable.mul hi.aestronglyMeasurable) (B n * Real.sqrt C)
        exact Eventually.of_forall fun ω => by
          rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (z n ω)]
          exact mul_le_mul (hM n ω) (hb n ω) (abs_nonneg _) ((norm_nonneg _).trans (hM n ω))
      have ho : (∫ ω, (M n * z n) ω ∂μ) = 0 := by
        rw [← integral_condExp (ℱ.le n)]
        have he : μ[M n * z n | ℱ n] =ᵐ[μ] (0 : Ω → ℝ) := by
          apply (condExp_mul_of_stronglyMeasurable_left (had n) hp hi).trans
          filter_upwards [hz n] with ω hw
          simp [hw]
        rw [integral_congr_ae he]; simp
      have ht : Integrable (fun ω => M n ω ^ 2 + 2 * (M n * z n) ω) μ :=
        (hM₂ n).add (hp.const_mul 2)
      have he (ω) : M (n+1) ω ^ 2 = M n ω ^ 2 + 2 * (M n * z n) ω + z n ω ^ 2 := by
        rw [hnext, Pi.add_apply, Pi.mul_apply]; ring
      simp_rw [he]
      rw [Finset.sum_range_succ, integral_add ht (hz₂ n), integral_add (hM₂ _) (hp.const_mul 2),
        integral_const_mul, ho, ih, mul_zero, add_zero]
  have hbound (n) : (∫ ω, M n ω ^ 2 ∂μ) ≤ C := by
    rw [hvar, ← integral_finsetSum _ (fun i _ => hz₂ i)]
    simpa using integral_mono (integrable_finsetSum _ (fun i _ => hz₂ i)) (integrable_const C)
      (show (fun ω => ∑ i ∈ Finset.range n, z i ω ^ 2) ≤ fun _ => C from hs n)
  let R : NNReal := ⟨C + 1, by positivity⟩
  have hL (n) : eLpNorm (M n) 1 μ ≤ (R : ENNReal) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hI n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hI n), ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ ω, M n ω ^ 2 + 1 ∂μ := by
        apply integral_mono (hI n).norm ((hM₂ n).add (integrable_const _))
        intro ω
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|M n ω| - 1), sq_abs (M n ω), sq_nonneg (M n ω)]
      _ ≤ C + 1 := by
        rw [integral_add (hM₂ n) (integrable_const _)]
        simpa using add_le_add_left (hbound n) (1 : ℝ)
  simpa only [M, Finset.sum_apply] using hmart.submartingale.exists_ae_tendsto_of_bdd hL

/-- A series of centered increments with deterministic square-summable envelopes
converges almost surely. -/
theorem centered_series_limit (ℱ : Filtration ℕ mΩ) (z : ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (hm : ∀ n, StronglyMeasurable[ℱ (n+1)] (z n))
    (hz : ∀ n, μ[z n | ℱ n] =ᵐ[μ] 0)
    (hb : ∀ n ω, |z n ω| ≤ c n) (hs : Summable fun n => c n ^ 2) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => ∑ i ∈ Finset.range n, z i ω) atTop (𝓝 l) := by
  apply centered_square_limit ℱ z hm hz (C := ∑' i, c i ^ 2) (by positivity)
  intro n ω
  apply le_trans _ (hs.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _))
  exact Finset.sum_le_sum fun i _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i ω) 2

end
end Lemmata.RLModelMismatch
