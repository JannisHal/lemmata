module

public import Lemmata.RLModelMismatch.Proof.FiniteSampling
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Function Filter
open scoped RealInnerProductSpace Topology
noncomputable section

lemma RobbinsMonro.div {a : ℕ → ℝ} (ha : RobbinsMonro a) {η : ℝ} (hη : 0 < η) :
    RobbinsMonro (fun n => a n / η) := by
  refine ⟨fun n => div_nonneg (ha.nonneg n) hη.le, ?_, ?_⟩
  · simp only [← Finset.sum_div]; exact ha.divergent.atTop_div_const hη
  · simp only [div_pow]; exact ha.square.div_const _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Negative radial drift and a linear bound on the mean give a contractive
Euler step. The auxiliary step is not a restriction on the training steps. -/
theorem drift_relaxation {m : ℝ} (hm : 0 < m) (L : ℝ) :
    ∃ η k : ℝ, 0 < η ∧ 0 ≤ k ∧ k < 1 ∧ ∀ x y : H,
      ⟪x,y⟫ ≤ -m * ‖x‖ ^ 2 → ‖y‖ ≤ L * ‖x‖ → ‖x + η • y‖ ≤ k * ‖x‖ := by
  let η := m / (1 + m ^ 2 + L ^ 2)
  have hη : 0 < η := by unfold η; positivity
  have he : η * (1 + m ^ 2 + L ^ 2) = m := div_mul_cancel₀ _ (by positivity)
  have hηL : η * L ^ 2 ≤ m := by linarith only [he, hη, mul_nonneg hη.le (sq_nonneg m)]
  have hηm : 0 ≤ 1 - η * m := by
    unfold η; rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg L]
  refine ⟨η, Real.sqrt (1 - η * m),hη,Real.sqrt_nonneg _,?_,fun x y hi hy => ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]; linarith only [mul_pos hη hm]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη,
    mul_pow, mul_pow, Real.sq_sqrt hηm]
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg η)
  linarith only [hb, mul_le_mul_of_nonneg_left hi hη.le,
    mul_le_mul_of_nonneg_right hηL (mul_nonneg hη.le (sq_nonneg ‖x‖))]

variable [FiniteDimensional ℝ H] {Ω J : Type*} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → J} {p : J → ℝ} {a : ℕ → ℝ}

/-- Stochastic approximation on the invariant affine space `v + U`. The drift
conditions need only hold on this space. No initial rank or boundedness test. -/
theorem ae_affine_drift (hp : IsProbabilityRow p)
    (hX : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (ha : RobbinsMonro a)
    (U : Submodule ℝ H) (v x₀ : H) (h₀ : x₀ - v ∈ U) (Y : H → J → H) (F : H → H)
    (hU : ∀ x j, Y x j ∈ U) (hmean : ∀ x, ∑ j, p j • Y x j = F x)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ x j, ‖Y x j - F x‖ ≤ C * (1 + ‖x - v‖))
    (hd : ∃ m L : ℝ, 0 < m ∧ ∀ x, x - v ∈ U →
      ⟪x - v,F x⟫ ≤ -m * ‖x - v‖ ^ 2 ∧ ‖F x‖ ≤ L * ‖x - v‖)
    (x : ℕ → Ω → H) (hinit : ∀ ω, x 0 ω = x₀)
    (hstep : ∀ n ω, x (n+1) ω = x n ω + a n • Y (x n ω) (X n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 v) := by
  obtain ⟨m,L,hm,hd⟩ := hd
  obtain ⟨η,k,hη,hk,hk₁,hrel⟩ := drift_relaxation (H := H) hm L
  let I := Fin (Module.finrank ℝ H)
  let T : (I → ℝ) ≃L[ℝ] H := (Module.finBasis ℝ H).equivFun.symm.toContinuousLinearEquiv
  let y := fun q => U.starProjection (T q)
  let w := fun q => v + y q
  have hw (q) : w q - v = y q := add_sub_cancel_left ..
  have hy (q) : ‖y q‖ ≤ ‖T q‖ := U.norm_starProjection_apply_le _
  let G := fun q => T.symm (y q + η • F (w q))
  let Z := fun q j => T.symm (y q + η • Y (w q) j)
  have hG (q) : ∑ j, p j • Z q j = G q := by
    simp only [Z, G, ← map_smul, ← map_sum, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, hp.2, one_smul, smul_comm (p _) η, ← Finset.smul_sum, hmean]
  have hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ q i j, |Z q j i - G q i| ≤ C * (1 + ‖q‖) := by
    obtain ⟨C,hC,hg⟩ := hg
    let A := T.toContinuousLinearMap
    let B := T.symm.toContinuousLinearMap
    refine ⟨‖B‖ * (η * (C * (1 + ‖A‖))), by positivity, fun q i j => ?_⟩
    apply (norm_le_pi_norm (Z q j - G q) i).trans
    change ‖T.symm _ - T.symm _‖ ≤ _
    rw [← map_sub, add_sub_add_left_eq_sub, ← smul_sub]
    apply (B.le_opNorm _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_assoc ‖B‖, mul_assoc η, mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hη.le
    apply (hg _ _).trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [hw]
    linarith only [(hy q).trans (A.le_opNorm q), norm_nonneg A, norm_nonneg q]
  let O : FiniteOracle I J := {
    p := fun _ => p
    prob := fun _ => hp
    target := fun q i j => Z q j i
    mean := G
    mean_eq := fun q i => by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hG q) i
    growth := hgrowth }
  have hc (q) : ‖T (O.mean q - 0)‖ ≤ k * ‖T (q - 0)‖ := by
    change ‖T (G q - 0)‖ ≤ _
    rw [sub_zero, sub_zero, show T (G q) = _ from T.apply_symm_apply _]
    obtain ⟨hi,hl⟩ := hd (w q) (by rw [hw]; exact U.starProjection_apply_mem _)
    rw [hw] at hi hl
    exact (hrel _ _ hi hl).trans (mul_le_mul_of_nonneg_left (hy q) hk)
  let W := fun n ω (_ : I) => X n ω
  have hs : RowSampling μ ℱ O.p W := ⟨fun n _ => hX.observed n (), fun n _ j => hX.law n () j⟩
  let b := fun n => a n / η
  let q := O.run b (T.symm (x₀ - v)) W
  have hu (n ω) : x n ω - v ∈ U := by
    induction n with
    | zero => rw [hinit]; exact h₀
    | succ n ih => rw [hstep, add_sub_right_comm]; exact U.add_mem ih (U.smul_mem _ (hU _ _))
  have he (ω n) : T (q n ω) = x n ω - v := by
    induction n with
    | zero => rw [hinit]; exact T.apply_symm_apply _
    | succ n ih =>
      have hr : q (n+1) ω = (1 - b n) • q n ω + b n • Z (q n ω) (X n ω) := by
        funext i; rfl
      have hy' : y (q n ω) = x n ω - v := by
        unfold y; rw [ih, U.starProjection_eq_self_iff.mpr (hu n ω)]
      rw [hr, map_add, map_smul, map_smul, ih]
      simp only [Z, w, T.apply_symm_apply, hy', add_sub_cancel]
      rw [smul_add, ← mul_smul, show b n * η = a n from div_mul_cancel₀ _ hη.ne',
        sub_smul, one_smul, hstep]
      abel
  filter_upwards [O.ae_run_limit_equiv b (T.symm (x₀ - v)) hs T (ha.div hη) 0 hk hk₁ hc] with ω hω
  have h : Tendsto (fun n => T (q n ω)) atTop (𝓝 (T 0)) := (T.continuous.tendsto 0).comp hω
  simpa only [he, sub_add_cancel, map_zero, zero_add] using h.add_const v

end
end Lemmata.RLModelMismatch
