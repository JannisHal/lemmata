module

public import Lemmata.RLModelMismatch.Proof.Trace

@[expose] public section

namespace Lemmata.RLModelMismatch
open Filter
open scoped Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normalized errors vanish for any positive nondecreasing scale. -/
private lemma normalized_noise_decay {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₁ : ∀ n, a n ≤ 1)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop)
    (x w m : ℕ → V) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hmono : ∀ n, b n ≤ b (n+1))
    (hw : ∀ n, ‖w n‖ ≤ k * ‖x n‖) {l : V} (hm : Tendsto m atTop (𝓝 l))
    (hstep : ∀ n, x (n+1) = (1 - a n) • x n + a n • w n + b n • (m (n+1) - m n)) :
    Tendsto (fun n => (b n)⁻¹ • x n) atTop (𝓝 0) := by
  let r := fun n => b n / b (n+1)
  let t := fun n => l - m n
  let u := fun n => (b n)⁻¹ • x n
  let y := fun n => u n + t n
  let c := fun n => 1 - r n * (1 - (1 - k) * a n)
  have hr (n) : 0 ≤ r n := div_nonneg (hb n).le (hb _).le
  have hr₁ (n) : r n ≤ 1 := (div_le_one (hb _)).mpr (hmono n)
  have hk' := sub_pos.mpr hk₁
  have hc' (n) : 0 ≤ 1 - (1 - k) * a n := sub_nonneg.mpr
    ((mul_le_of_le_one_left (ha n) (by linarith)).trans (ha₁ n))
  have hca (n) : (1 - k) * a n ≤ c n := by
    unfold c
    linarith only [mul_le_of_le_one_left (hc' n) (hr₁ n)]
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using (tendsto_const_nhds (x := l)).sub hm
  have hy : Tendsto (fun n => ‖y n‖) atTop (𝓝 0) := by
    apply vanishes_of_relaxed_descent (a := c) (fun _ => norm_nonneg _)
      (fun n => (mul_nonneg hk'.le (ha n)).trans (hca n))
      (fun n => sub_le_self _ (mul_nonneg (hr n) (hc' n)))
    · apply tendsto_atTop_mono _ (hs.const_mul_atTop hk')
      intro n
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hca i
    intro ε hε
    have hsmall : ∀ᶠ n in atTop, ‖t n‖ < (1 - k) * ε / 2 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually (gt_mem_nhds (by positivity))
    filter_upwards [hsmall, (tendsto_add_atTop_nat 1).eventually hsmall] with n hn hn'
    have he : y (n+1) = r n • ((1 - a n) • y n + a n • ((b n)⁻¹ • w n) + a n • t n) +
        (1 - r n) • t (n+1) := by
      have hx : (b (n+1))⁻¹ • x (n+1) = r n • ((1 - a n) • u n + a n • ((b n)⁻¹ • w n) +
          (m (n+1) - m n)) := by
        rw [hstep, show r n = (b (n+1))⁻¹ * b n by unfold r; rw [div_eq_inv_mul], mul_smul]
        congr 1
        unfold u
        rw [smul_add, smul_add, smul_comm (b n) (1 - a n), smul_comm (b n) (a n),
          smul_inv_smul₀ (hb n).ne', smul_inv_smul₀ (hb n).ne']
      change (b (n+1))⁻¹ • x (n+1) + _ = _
      rw [hx]
      simp only [y, t, sub_smul, one_smul, smul_add, smul_sub]
      abel
    have hw' : ‖(b n)⁻¹ • w n‖ ≤ k * (‖y n‖ + ‖t n‖) := by
      have hu : ‖u n‖ ≤ ‖y n‖ + ‖t n‖ := by
        simpa [y] using norm_sub_le (y n) (t n)
      apply le_trans _ (mul_le_mul_of_nonneg_left hu hk)
      unfold u
      rw [norm_smul, norm_smul, mul_left_comm k]
      exact mul_le_mul_of_nonneg_left (hw n) (norm_nonneg _)
    have hmid : ‖(1 - a n) • y n + a n • ((b n)⁻¹ • w n) + a n • t n‖ ≤
        (1 - (1 - k) * a n) * ‖y n‖ + (1 - k) * a n * ε := by
      apply (norm_add_le ..).trans
      apply (add_le_add_left (norm_add_le ..) _).trans
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha n),
        abs_of_nonneg (sub_nonneg.mpr (ha₁ n))] at hw' ⊢
      have hn₂ : (1 + k) * ‖t n‖ ≤ (1 - k) * ε := by nlinarith [norm_nonneg (t n)]
      linarith only [mul_le_mul_of_nonneg_left hw' (ha n), mul_le_mul_of_nonneg_left hn₂ (ha n)]
    rw [he]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hr n),
      abs_of_nonneg (sub_nonneg.mpr (hr₁ n))]
    have hn₁ : ‖t (n+1)‖ ≤ ε := by nlinarith
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hmid (hr n),
      mul_le_mul_of_nonneg_left hn₁ (sub_nonneg.mpr (hr₁ n))]
  simpa [y] using (tendsto_zero_iff_norm_tendsto_zero.mpr hy).sub ht

/-- The contraction can be measured in different coordinates from those used
for the running maximum and the noise envelope. -/
theorem normalized_noise_limit_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V ≃L[ℝ] W) {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₁ : ∀ n, a n ≤ 1)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop)
    (x w m : ℕ → V) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hmax : ∀ n, b (n+1) = max (b n) ‖x (n+1)‖)
    (hw : ∀ n, ‖L (w n)‖ ≤ k * ‖L (x n)‖) {l : V} (hm : Tendsto m atTop (𝓝 l))
    (hstep : ∀ n, x (n+1) = (1 - a n) • x n + a n • w n + b n • (m (n+1) - m n)) :
    Tendsto x atTop (𝓝 0) := by
  have hy := normalized_noise_decay hk hk₁ a ha ha₁ hs (L ∘ x) (L ∘ w) (L ∘ m) b hb
    (fun n => by rw [hmax]; exact le_max_left ..) hw ((L.continuous.tendsto l).comp hm)
    (fun n => by simp only [Function.comp_apply, hstep n, map_add, map_smul, map_sub])
  let u := fun n => (b n)⁻¹ • x n
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u, Function.comp_def, map_smul, L.symm_apply_apply, map_zero] using
      (L.symm.continuous.tendsto 0).comp hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_zero_iff_norm_tendsto_zero.mp hu).eventually
    (gt_mem_nhds zero_lt_one))
  have hb' (n) (hn : N ≤ n) : b n = b N := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hu' := hN (n+1) (by omega)
      unfold u at hu'
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hb _)), inv_mul_lt_iff₀ (hb _),
        mul_one] at hu'
      rw [hmax] at hu' ⊢
      exact (max_eq_left (le_of_not_gt (fun h => by rw [max_eq_right h.le] at hu'; exact irrefl _ hu'))).trans ih
  have hz : Tendsto (fun n => b N • u n) atTop (𝓝 0) := by simpa using hu.const_smul (b N)
  apply hz.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  dsimp only [u]
  rw [← hb' n hn, smul_inv_smul₀ (hb n).ne']

/-- A convergent series of normalized disturbances suffices for convergence.
The predictable scale is the maximum of a positive baseline and past error norms;
we do not assume the path is bounded. -/
theorem normalized_noise_limit {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₁ : ∀ n, a n ≤ 1)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop)
    (x w m : ℕ → V) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hmax : ∀ n, b (n+1) = max (b n) ‖x (n+1)‖)
    (hw : ∀ n, ‖w n‖ ≤ k * ‖x n‖) {l : V} (hm : Tendsto m atTop (𝓝 l))
    (hstep : ∀ n, x (n+1) = (1 - a n) • x n + a n • w n + b n • (m (n+1) - m n)) :
    Tendsto x atTop (𝓝 0) :=
  normalized_noise_limit_equiv (ContinuousLinearEquiv.refl ℝ V) hk hk₁ a ha ha₁ hs x w m b hb
    hmax hw hm hstep

end
end Lemmata.RLModelMismatch
