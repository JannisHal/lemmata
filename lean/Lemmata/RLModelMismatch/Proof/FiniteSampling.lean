module

public import Lemmata.RLModelMismatch.Proof.Martingale
public import Lemmata.RLModelMismatch.Proof.Pathwise

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology
noncomputable section

/-- Deterministic relaxation steps, on the global clock or one row's visit clock. -/
structure RobbinsMonro (a : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ a n
  divergent : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop
  square : Summable fun n => a n ^ 2

/-- The two sum conditions already imply eventual relaxation. Earlier steps
can exceed one; removing any finite prefix preserves divergence. -/
lemma RobbinsMonro.tail {a : ℕ → ℝ} (ha : RobbinsMonro a) :
    ∃ N : ℕ, (∀ n, a (n + N) ≤ 1) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, a (i + N)) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.square.tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one))
  refine ⟨N, fun n => ?_, tendsto_atTop.2 fun b => ?_⟩
  · have h : a (n + N) ^ 2 < 1 := hN _ (Nat.le_add_left N n)
    nlinarith
  · filter_upwards [((tendsto_add_atTop_iff_nat N).mpr ha.divergent).eventually
      (eventually_ge_atTop (b + ∑ i ∈ Finset.range N, a i))] with n hn
    rw [Nat.add_comm n N, Finset.sum_range_add] at hn
    simpa only [add_comm N] using (show b ≤ ∑ i ∈ Finset.range n, a (N+i) by linarith only [hn])

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Each observation has its specified conditional marginal given the pre-step
history. There is no independence requirement *between* coordinates. -/
structure RowSampling (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (p : I → J → ℝ)
    (X : ℕ → Ω → I → J) : Prop where
  observed : ∀ n i, Measurable[ℱ (n+1)] (fun ω => X n ω i)
  law : ∀ n i j, μ[Set.indicator {ω | X n ω i = j} (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
    fun _ => p i j

/-- Conditional centering for a finite observation with a possibly random law. -/
lemma sample_centered_predictable (ℱ : Filtration ℕ mΩ) (n : ℕ) {X : Ω → J} {p : Ω → J → ℝ}
    (hX : Measurable[ℱ (n+1)] X)
    (hlaw : ∀ j, μ[Set.indicator {ω | X ω = j} (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ] fun ω => p ω j)
    (f : J → Ω → ℝ) {C : ℝ}
    (hm : ∀ j, StronglyMeasurable[ℱ n] (f j)) (hb : ∀ j ω, |f j ω| ≤ C)
    (hz : ∀ ω, ∑ j, p ω j * f j ω = 0) :
    StronglyMeasurable[ℱ (n+1)] (fun ω => f (X ω) ω) ∧
      μ[fun ω => f (X ω) ω | ℱ n] =ᵐ[μ] 0 := by
  let D := fun j => Set.indicator {ω | X ω = j} (fun _ => (1 : ℝ))
  have hd (j) : StronglyMeasurable[ℱ (n+1)] (D j) :=
    stronglyMeasurable_const.indicator (hX (measurableSet_singleton j))
  have hi (j) : Integrable (D j) μ := (integrable_const (1 : ℝ)).indicator
    (ℱ.le _ _ (hX (measurableSet_singleton j)))
  have hp (j) : StronglyMeasurable[ℱ (n+1)] (f j * D j) :=
    ((hm j).mono (ℱ.mono n.le_succ)).mul (hd j)
  have hpi (j) : Integrable (f j * D j) μ := by
    apply Integrable.of_bound ((hp j).mono (ℱ.le _)).aestronglyMeasurable C
    apply Eventually.of_forall
    intro ω
    by_cases h : X ω = j
    · simpa [D, h, Real.norm_eq_abs] using hb j ω
    · simpa [D, h] using (abs_nonneg _).trans (hb j ω)
  have he : (fun ω => f (X ω) ω) = ∑ j, f j * D j := by
    classical
    funext ω
    simp [Finset.sum_apply, D, Set.indicator, eq_comm]
  rw [he]
  refine ⟨Finset.stronglyMeasurable_sum _ fun j _ => hp j, ?_⟩
  apply (condExp_finsetSum (fun j _ => hpi j) (ℱ n)).trans
  have hterm : ∀ᵐ ω ∂μ, ∀ j, μ[f j * D j | ℱ n] ω = p ω j * f j ω := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hm j) (hpi j) (hi j), hlaw j]
      with ω h₁ h₂
    rw [h₁, Pi.mul_apply, show μ[D j | ℱ n] ω = p ω j from h₂, mul_comm]
  filter_upwards [hterm] with ω hw
  simp only [Finset.sum_apply, hw, hz, Pi.zero_apply]

omit [Fintype I] in
/-- Conditional averaging of an arbitrary bounded history-dependent table. -/
lemma RowSampling.sample_centered {ℱ : Filtration ℕ mΩ} {p : I → J → ℝ} {X : ℕ → Ω → I → J}
    (hX : RowSampling μ ℱ p X) (n : ℕ) (i : I) (f : J → Ω → ℝ) {C : ℝ}
    (hm : ∀ j, StronglyMeasurable[ℱ n] (f j)) (hb : ∀ j ω, |f j ω| ≤ C)
    (hz : ∀ ω, ∑ j, p i j * f j ω = 0) :
    StronglyMeasurable[ℱ (n+1)] (fun ω => f (X n ω i) ω) ∧
      μ[fun ω => f (X n ω i) ω | ℱ n] =ᵐ[μ] 0 :=
  sample_centered_predictable ℱ n (p := fun _ => p i) (hX.observed n i) (hX.law n i) f hm hb hz

/-- A finite observation model. Both synchronous and one-row updates evaluate
the target at the pre-step table. The observation law is supplied separately. -/
structure FiniteOracle (I J : Type*) [Fintype I] [Fintype J] where
  p : I → J → ℝ
  prob : ∀ i, IsProbabilityRow (p i)
  target : (I → ℝ) → I → J → ℝ
  mean : (I → ℝ) → I → ℝ
  mean_eq : ∀ q i, ∑ j, p i j * target q i j = mean q i
  growth : ∃ L : ℝ, 0 ≤ L ∧ ∀ q i j, |target q i j - mean q i| ≤ L * (1 + ‖q‖)

namespace FiniteOracle
variable (O : FiniteOracle I J) (a : ℕ → ℝ) (q₀ : I → ℝ)

/-- Iterate on the length-n history, retaining a running maximum only for the proof.
The reference vector `v` affects the scale, never the updated table. -/
def history (v : I → ℝ) : (n : ℕ) → (Fin n → I → J) → (I → ℝ) × ℝ
  | 0, _ => (q₀, max (1 + ‖v‖) ‖q₀ - v‖)
  | n+1, h =>
    let prev := history v n (fun t => h t.castSucc)
    let q := fun i => (1 - a n) * prev.1 i + a n * O.target prev.1 i (h (Fin.last n) i)
    (q, max prev.2 ‖q - v‖)

variable (X : ℕ → Ω → I → J)

/-- The actual recursion uses just the samples and the relaxed target. -/
def run : ℕ → Ω → I → ℝ
  | 0, _ => q₀
  | n+1, ω =>
    let q := run n ω
    fun i => (1 - a n) * q i + a n * O.target q i (X n ω i)

def scale (v : I → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (O.history a q₀ v n (fun t => X t ω)).2

section Histories
omit [MeasurableSpace J] [MeasurableSingletonClass J] mΩ

lemma history_run (v : I → ℝ) (n : ℕ) (ω : Ω) :
    (O.history a q₀ v n (fun t => X t ω)).1 = O.run a q₀ X n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history, run]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

lemma scale_next (v : I → ℝ) (n : ℕ) (ω : Ω) :
    O.scale a q₀ X v (n+1) ω = max (O.scale a q₀ X v n ω) ‖O.run a q₀ X (n+1) ω - v‖ := by
  rw [← O.history_run a q₀ X v]
  rfl

lemma scale_bounds (v : I → ℝ) (n : ℕ) (ω : Ω) :
    1 + ‖v‖ ≤ O.scale a q₀ X v n ω ∧ ‖O.run a q₀ X n ω - v‖ ≤ O.scale a q₀ X v n ω := by
  induction n with
  | zero => exact ⟨le_max_left .., le_max_right ..⟩
  | succ n ih => rw [scale_next]; exact ⟨ih.1.trans (le_max_left ..), le_max_right ..⟩

end Histories

variable {X} {ℱ : Filtration ℕ mΩ} (hX : RowSampling μ ℱ O.p X)
include hX

/-- Any real statistic of the current table and running maximum is measurable and
integrable. At a fixed finite time there are only finitely many possible histories. -/
theorem history_statistic (v : I → ℝ) (n : ℕ) (f : (I → ℝ) → ℝ → ℝ) : (
    let u := fun ω => f (O.run a q₀ X n ω) (O.scale a q₀ X v n ω)
    StronglyMeasurable[ℱ n] u ∧ Integrable u μ) := by
  let past := fun ω (t : Fin n) => X t ω
  let F := fun h => f (O.history a q₀ v n h).1 (O.history a q₀ v n h).2
  have hm : Measurable[ℱ n] past := by
    refine @Measurable.of_eval _ _ _ (ℱ n) _ _ fun t => ?_
    refine @Measurable.of_eval _ _ _ (ℱ n) _ _ fun i => ?_
    exact (hX.observed t i).mono (ℱ.mono t.isLt) le_rfl
  have hs : StronglyMeasurable[ℱ n] (F ∘ past) := ((measurable_of_finite F).comp hm).stronglyMeasurable
  have he : (fun ω => f (O.run a q₀ X n ω) (O.scale a q₀ X v n ω)) = F ∘ past := by
    funext ω; rw [← O.history_run a q₀ X v]; rfl
  dsimp only
  rw [he]
  obtain ⟨C, hC⟩ := (Set.finite_range (fun h => ‖F h‖)).bddAbove
  exact ⟨hs, Integrable.of_bound (hs.mono (ℱ.le n)).aestronglyMeasurable C
    (Eventually.of_forall fun ω => hC ⟨past ω, rfl⟩)⟩

/-- A contraction in any linearly equivalent norm suffices. The noise envelope
and finite histories are still measured in ordinary table coordinates. -/
theorem ae_run_limit_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : (I → ℝ) ≃L[ℝ] W) (ha : RobbinsMonro a) (v : I → ℝ) {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ q, ‖T (O.mean q - v)‖ ≤ k * ‖T (q - v)‖) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => O.run a q₀ X n ω) atTop (𝓝 v) := by
  obtain ⟨L, hL, hg⟩ := O.growth
  let q := O.run a q₀ X
  let b := O.scale a q₀ X v
  have hb (n ω) : 0 < b n ω := (by positivity : 0 < 1 + ‖v‖).trans_le
    (O.scale_bounds a q₀ X v n ω).1
  let f := fun (n : ℕ) (i : I) (j : J) (ω : Ω) => a n / b n ω *
    (O.target (q n ω) i j - O.mean (q n ω) i)
  let z := fun n i ω => f n i (X n ω i) ω
  have hbound (n i j ω) : |f n i j ω| ≤ 2 * L * a n := by
    have hs := O.scale_bounds a q₀ X v n ω
    have hq : 1 + ‖q n ω‖ ≤ 2 * b n ω := by
      have he : ‖q n ω‖ ≤ ‖q n ω - v‖ + ‖v‖ := by simpa using norm_add_le (q n ω - v) v
      unfold b q at *
      linarith only [hs.1, hs.2, he]
    unfold f
    rw [abs_mul, abs_of_nonneg (div_nonneg (ha.nonneg n) (hb n ω).le)]
    apply le_trans (mul_le_mul_of_nonneg_left ((hg (q n ω) i j).trans
      (mul_le_mul_of_nonneg_left hq hL)) (div_nonneg (ha.nonneg n) (hb n ω).le))
    have hp := hb n ω
    exact le_of_eq (by field_simp)
  have hcond (n i) : StronglyMeasurable[ℱ (n+1)] (z n i) ∧ μ[z n i | ℱ n] =ᵐ[μ] 0 := by
    apply hX.sample_centered n i (f n i) _ (hbound n i)
    · intro ω
      calc
        _ = a n / b n ω * ((∑ j, O.p i j * O.target (q n ω) i j) -
            (∑ j, O.p i j) * O.mean (q n ω) i) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          unfold f
          ring
        _ = 0 := by rw [O.mean_eq, (O.prob i).2]; ring
    · intro j
      exact (O.history_statistic a q₀ hX v n (fun x c =>
        a n / c * (O.target x i j - O.mean x i))).1
  have hsum : Summable fun n => (2 * L * a n)^2 := by
    simp only [mul_pow]
    exact ha.square.mul_left _
  have hconv : ∀ᵐ ω ∂μ, ∀ i, ∃ l, Tendsto (fun n => ∑ j ∈ Finset.range n, z j i ω) atTop (𝓝 l) := by
    exact ae_all_iff.mpr fun i => centered_series_limit ℱ (fun n => z n i) _
      (fun n => (hcond n i).1) (fun n => (hcond n i).2) (fun n ω => hbound n i _ ω) hsum
  filter_upwards [hconv] with ω hω
  choose l hl' using hω
  let m := fun n i => ∑ j ∈ Finset.range n, z j i ω
  have hm : Tendsto m atTop (𝓝 l) := tendsto_pi_nhds.mpr hl'
  have hstep (n) : q (n+1) ω - v = (1 - a n) • (q n ω - v) +
      a n • (O.mean (q n ω) - v) + b n ω • (m (n+1) - m n) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m,
      Finset.sum_range_succ, add_sub_cancel_left, z, f]
    rw [show q (n+1) ω i = (1 - a n) * q n ω i + a n * O.target (q n ω) i (X n ω i) by
      unfold q; rw [run]]
    have hp := hb n ω
    field_simp
    ring
  obtain ⟨N, hN, hs⟩ := ha.tail
  have hx := normalized_noise_limit_equiv T hk hk₁ (fun n => a (n+N)) (fun _ => ha.nonneg _) hN hs
    (fun n => q (n+N) ω - v) (fun n => O.mean (q (n+N) ω) - v) (fun n => m (n+N)) (fun n => b (n+N) ω)
    (fun n => hb _ ω) (fun n => by rw [Nat.add_right_comm n 1]; exact O.scale_next a q₀ X v _ ω)
    (fun n => hl _) ((tendsto_add_atTop_iff_nat N).mpr hm)
    (fun n => by rw [Nat.add_right_comm n 1]; exact hstep _)
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [sub_add_cancel, zero_add] using hx.add_const v

/-- Synchronous stochastic approximation for a finite observation model. The
mean need only contract toward the given fixed point. No iterate bound, coordinate
independence, or a priori summability of the realized noise is assumed. -/
theorem ae_run_limit (ha : RobbinsMonro a) (v : I → ℝ) {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ q, ‖O.mean q - v‖ ≤ k * ‖q - v‖) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => O.run a q₀ X n ω) atTop (𝓝 v) :=
  O.ae_run_limit_equiv a q₀ hX (ContinuousLinearEquiv.refl ℝ _) ha v hk hk₁ hl

end FiniteOracle
end
end Lemmata.RLModelMismatch
