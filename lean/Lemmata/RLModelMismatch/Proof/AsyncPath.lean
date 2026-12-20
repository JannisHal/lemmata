module

public import Lemmata.RLModelMismatch.Proof.Pathwise

@[expose] public section

namespace Lemmata.RLModelMismatch
open Filter
open scoped Topology
noncomputable section

variable {I : Type*} [Fintype I]

/-- Each coordinate may relax on its own clock. A uniform bound on the
normalized input can be repeatedly improved by the contraction factor. -/
private lemma async_decay {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (a : ℕ → I → ℝ) (ha : ∀ n i, 0 ≤ a n i) (ha₁ : ∀ n i, a n i ≤ 1)
    (hs : ∀ i, Tendsto (fun n => ∑ j ∈ Finset.range n, a j i) atTop atTop)
    (u y : ℕ → I → ℝ) (hu : ∀ n, ‖u n‖ ≤ 1) (ht : Tendsto (fun n => y n - u n) atTop (𝓝 0))
    (hstep : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i,
      |y (n+1) i| ≤ (1 - a n i) * |y n i| + a n i * (k * ‖u n‖ + ε)) :
    Tendsto u atTop (𝓝 0) := by
  have h (m : ℕ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖u n‖ ≤ k^m + ε := by
    induction m with
    | zero =>
      intro ε hε
      exact Eventually.of_forall fun n => (hu n).trans (by rw [pow_zero]; linarith)
    | succ m ih =>
      intro ε hε
      let d := ε / 4
      have hd : 0 < d := by unfold d; positivity
      let R := k^(m+1) + 2*d
      have he : ∀ᶠ n in atTop, ∀ i, |y (n+1) i| ≤ (1-a n i)*|y n i| + a n i * R := by
        filter_upwards [ih d hd, hstep d hd] with n hn hs'
        intro i
        apply (hs' i).trans
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (ha n i)
        unfold R
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_left hn hk, mul_le_of_le_one_left hd.le hk₁.le]
      have hy : ∀ᶠ n in atTop, ∀ i, |y n i| ≤ R + d := by
        apply eventually_all.mpr
        intro i
        let z := fun n => max (|y n i| - R) 0
        have hz : Tendsto z atTop (𝓝 0) := by
          apply vanishes_of_relaxed_descent (a := fun n => a n i) (fun _ => le_max_right ..)
            (fun n => ha n i) (fun n => ha₁ n i) (hs i)
          intro b hb
          filter_upwards [he] with n hn
          have h₁ := mul_le_mul_of_nonneg_left (show |y n i| - R ≤ z n from le_max_left ..)
            (sub_nonneg.mpr (ha₁ n i))
          exact max_le (by linarith only [hn i, h₁, mul_nonneg (ha n i) hb.le])
            (add_nonneg (mul_nonneg (sub_nonneg.mpr (ha₁ n i)) (le_max_right ..)) (mul_nonneg (ha n i) hb.le))
        filter_upwards [hz.eventually (gt_mem_nhds hd)] with n hn
        linarith only [show |y n i| - R < d from (le_max_left ..).trans_lt hn]
      filter_upwards [hy, (tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually (gt_mem_nhds hd)]
        with n hn hn'
      have hy' : ‖y n‖ ≤ R + d := (pi_norm_le_iff_of_nonneg (by unfold R; positivity)).mpr (hn)
      have he' : ‖u n‖ ≤ ‖y n‖ + ‖y n - u n‖ := by simpa using norm_sub_le (y n) (y n - u n)
      unfold R d at *
      linarith only [hy',he',hn']
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_order.mpr
  refine ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le (norm_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) hk₁
  filter_upwards [h m _ (half_pos hε)] with n hn
  linarith only [hm, hn]

/-- A convergent normalized noise series suffices for arbitrary coordinate
clocks. No frequency lower bound or bounded inter-visit gap is assumed. -/
theorem async_noise_limit {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (a : ℕ → I → ℝ) (ha : ∀ n i, 0 ≤ a n i) (ha₁ : ∀ n i, a n i ≤ 1)
    (hs : ∀ i, Tendsto (fun n => ∑ j ∈ Finset.range n, a j i) atTop atTop)
    (x w m : ℕ → I → ℝ) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (h₀ : ‖x 0‖ ≤ b 0)
    (hmax : ∀ n, b (n+1) = max (b n) ‖x (n+1)‖)
    (hw : ∀ n, ‖w n‖ ≤ k * ‖x n‖) {l : I → ℝ} (hm : Tendsto m atTop (𝓝 l))
    (hstep : ∀ n i, x (n+1) i = (1 - a n i) * x n i + a n i * w n i + b n * (m (n+1) i - m n i)) :
    Tendsto x atTop (𝓝 0) := by
  let r := fun n => b n / b (n+1)
  let t := fun n => l - m n
  let u := fun n => (b n)⁻¹ • x n
  let y := fun n => u n + t n
  let c := fun n i => 1 - r n * (1 - a n i)
  have hr (n) : 0 ≤ r n := div_nonneg (hb n).le (hb _).le
  have hr₁ (n) : r n ≤ 1 := (div_le_one (hb _)).mpr (by rw [hmax]; exact le_max_left ..)
  -- A scale increase only enlarges the effective relaxation step.
  have hca (n i) : a n i ≤ c n i := by
    unfold c
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (ha₁ n i)) (hr₁ n)]
  have hub (n) : ‖u n‖ ≤ 1 := by
    have hb' : ‖x n‖ ≤ b n := by
      cases n with
      | zero => exact h₀
      | succ n => rw [hmax]; exact le_max_right ..
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hb _)),
      inv_mul_le_iff₀ (hb n), mul_one]; exact hb'
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using (tendsto_const_nhds (x := l)).sub hm
  have hu : Tendsto u atTop (𝓝 0) := by
    apply async_decay hk hk₁ c (fun n i => (ha n i).trans (hca n i))
      (fun n i => sub_le_self _ (mul_nonneg (hr n) (sub_nonneg.mpr (ha₁ n i))))
      (fun i => tendsto_atTop_mono (fun n => Finset.sum_le_sum fun j _ => hca j i) (hs i)) u y hub
    · simpa only [y, add_sub_cancel_left] using ht
    intro ε hε
    have hsmall := (tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually (gt_mem_nhds hε)
    filter_upwards [hsmall, (tendsto_add_atTop_nat 1).eventually hsmall] with n hn hn'
    intro i
    have he : y (n+1) i = r n * (1-a n i) * y n i +
        r n * a n i * ((b n)⁻¹ * w n i + t n i) + (1-r n)*t (n+1) i := by
      have hn₀ := hb n
      have hn₁ := hb (n+1)
      simp only [y, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t, Pi.sub_apply, hstep, r]
      field_simp; ring
    have hw' : |(b n)⁻¹ * w n i| ≤ k * ‖u n‖ := by
      unfold u
      rw [abs_mul, norm_smul, Real.norm_eq_abs, mul_left_comm k]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (w n) i).trans (hw n)) (abs_nonneg _)
    have hb₁ := (abs_add_le ..).trans (add_le_add hw' ((norm_le_pi_norm (t n) i).trans hn.le))
    have hb₂ : |t (n+1) i| ≤ k * ‖u n‖ + ε :=
      ((norm_le_pi_norm (t (n+1)) i).trans hn'.le).trans (le_add_of_nonneg_left (mul_nonneg hk (norm_nonneg _)))
    rw [he]
    apply (abs_add_le ..).trans
    apply (add_le_add_left (abs_add_le ..) _).trans
    rw [abs_mul (r n * (1 - a n i)), abs_mul (r n * a n i), abs_mul (1 - r n),
      abs_of_nonneg (mul_nonneg (hr n) (sub_nonneg.mpr (ha₁ n i))),
      abs_of_nonneg (mul_nonneg (hr n) (ha n i)), abs_of_nonneg (sub_nonneg.mpr (hr₁ n))]
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hb₁ (mul_nonneg (hr n) (ha n i)),
      mul_le_mul_of_nonneg_left hb₂ (sub_nonneg.mpr (hr₁ n))]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_zero_iff_norm_tendsto_zero.mp hu).eventually
    (gt_mem_nhds zero_lt_one))
  -- A new record would put the normalized error back at norm one.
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

end
end Lemmata.RLModelMismatch
