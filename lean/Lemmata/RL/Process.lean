module

public import Lemmata.RL.Independent
public import Lemmata.RL.Rows
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

@[expose] public section

namespace Lemmata.RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

/-- A countable information state, updated using a fresh finite-valued observation. -/
structure Process (H S : Type*) [Fintype S] where
  next : H → S → H
  p : H → StateValues S
  prob : ∀ h, IsProbabilityRow (p h)

namespace Process
variable {H S : Type*} [Fintype S] [Countable H] [MeasurableSpace H] [MeasurableSingletonClass H]
  [MeasurableSpace S] [MeasurableSingletonClass S] (P : Process H S)

abbrev Draws (H S : Type*) := ℕ × H → S

/-- The order of play: read the history, use its fresh row draw, update the history. -/
def path (h : H) : ℕ → Draws H S → H
  | 0, _ => h
  | n+1, ω => P.next (path h n ω) (ω (n, path h n ω))

lemma path_adapted (h : H) (n : ℕ) : Measurable[pastDraws H S n] (P.path h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let ℱ := pastDraws H S
    have ho (i : H) : Measurable[ℱ (n+1)] (fun ω : Draws H S => ω (n,i)) :=
      (product_sampling P.p P.prob).2.observed n i
    have hm : @Measurable (Draws H S × H) H (@Prod.instMeasurableSpace _ _ (ℱ (n+1)) _)
        _ (fun x => P.next x.2 (x.1 (n,x.2))) :=
      measurable_from_prod_countable_left fun i => (measurable_of_countable (P.next i)).comp (ho i)
    exact hm.comp (measurable_id.prodMk (ih.mono (ℱ.mono n.le_succ) le_rfl))

lemma path_integrable (h : H) (n : ℕ) (v : H → ℝ) {B : ℝ} (hb : ∀ i, |v i| ≤ B) :
    Integrable (fun ω => v (P.path h n ω)) (productLaw P.p P.prob) := by
  have hm := (measurable_of_countable v).comp ((P.path_adapted h n).mono ((pastDraws H S).le n) le_rfl)
  exact Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun ω =>
    (Real.norm_eq_abs _).le.trans (hb _))

omit [Countable H] [MeasurableSpace H] [MeasurableSingletonClass H]
  [MeasurableSpace S] [MeasurableSingletonClass S] in
lemma abs_mean_le (h : H) (v : H → ℝ) {B : ℝ} (hb : ∀ i, |v i| ≤ B) :
    |rowDot (P.p h) (v ∘ P.next h)| ≤ B := by
  apply (abs_rowDot_le _ _).trans
  rw [rowL1_eq_one (P.prob h), one_mul]
  exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hb h))).mpr fun _ =>
    (Real.norm_eq_abs _).le.trans (hb _)

/-- Conditional continuation at an adaptively selected row. -/
theorem path_centered (h : H) (n : ℕ) (v : H → ℝ) {B : ℝ} (hb : ∀ i, |v i| ≤ B) :
    (productLaw P.p P.prob)[fun ω => v (P.path h (n+1) ω) -
      rowDot (P.p (P.path h n ω)) (v ∘ P.next (P.path h n ω)) | pastDraws H S n] =ᵐ[
        productLaw P.p P.prob] 0 := by
  let μ := productLaw P.p P.prob
  let ℱ := pastDraws H S
  let g := fun i => rowDot (P.p i) (v ∘ P.next i)
  let D := fun i j => v (P.next i j) - g i
  let Y := fun ω => v (P.path h (n+1) ω) - g (P.path h n ω)
  have hg (i) : |g i| ≤ B := P.abs_mean_le i v hb
  have hi : Integrable Y μ := (P.path_integrable h (n+1) v hb).sub (P.path_integrable h n g hg)
  have hz : ∀ᵐ ω ∂μ, ∀ i, P.path h n ω = i → μ[Y | ℱ n] ω = 0 := by
    apply ae_all_iff.mpr
    intro i
    let Z := fun ω : Draws H S => D i (ω (n,i))
    have hb' (j) : |D i j| ≤ B + B := (abs_sub _ _).trans (add_le_add (hb _) (hg i))
    have hsum : ∑ j, P.p i j * D i j = 0 := by
      simp only [D, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (P.prob i).2, one_mul]
      exact sub_self _
    obtain ⟨hm, he⟩ := (product_sampling P.p P.prob).2.sample_centered n i
      (fun j _ => D i j) (fun _ => stronglyMeasurable_const) (fun j _ => hb' j) (fun _ => hsum)
    have hzi : Integrable Z μ := Integrable.of_bound ((hm.mono (ℱ.le _)).aestronglyMeasurable)
      (B+B) (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hb' _))
    let A := {ω | P.path h n ω = i}
    have hA : MeasurableSet[ℱ n] A := P.path_adapted h n (measurableSet_singleton i)
    have hAZ : A.indicator Y = A.indicator Z := by
      funext ω
      by_cases hw : ω ∈ A
      · have ht : P.path h n ω = i := hw
        simp [Set.indicator_of_mem hw, Y, Z, path, ht, D]
      · simp [Set.indicator_of_notMem hw]
    have heq := condExp_indicator hi hA
    rw [hAZ] at heq
    filter_upwards [heq.symm.trans (condExp_indicator hzi hA), he] with ω hw heω
    intro ha
    rw [Set.indicator_of_mem (show ω ∈ A from ha), Set.indicator_of_mem (show ω ∈ A from ha)] at hw
    exact hw.trans heω
  filter_upwards [hz] with ω hw using hw _ rfl

lemma next_integral (h : H) (n : ℕ) (v : H → ℝ) {B : ℝ} (hb : ∀ i, |v i| ≤ B) :
    (∫ ω, v (P.path h (n+1) ω) ∂productLaw P.p P.prob) =
      ∫ ω, rowDot (P.p (P.path h n ω)) (v ∘ P.next (P.path h n ω)) ∂productLaw P.p P.prob := by
  have he := integral_congr_ae (P.path_centered h n v hb)
  rw [integral_condExp ((pastDraws H S).le n), integral_sub (P.path_integrable h (n+1) v hb)
    (P.path_integrable h n _ (fun i => P.abs_mean_le i v hb))] at he
  exact sub_eq_zero.mp (by simpa using he)

/-- Expected discounted cost, with the infinite sum taken on each realized path. -/
def payoff (d : ℝ) (g : H → ℝ) (h : H) : ℝ :=
  ∫ ω, ∑' n, d ^ n * g (P.path h n ω) ∂productLaw P.p P.prob

variable {d : ℝ}

/-- The expected discounted return is the sum of the expected stage costs. -/
theorem discounted_cost (hd : 0 ≤ d) (hd₁ : d < 1) (h : H) (g : H → ℝ) {G : ℝ} (hg : ∀ i, |g i| ≤ G) :
    Integrable (fun ω => ∑' n, d ^ n * g (P.path h n ω)) (productLaw P.p P.prob) ∧
    |P.payoff d g h| ≤ G / (1-d) ∧
    HasSum (fun n => d ^ n * ∫ ω, g (P.path h n ω) ∂productLaw P.p P.prob) (P.payoff d g h) := by
  let μ := productLaw P.p P.prob
  let f := fun n ω => d ^ n * g (P.path h n ω)
  have hs := (summable_geometric_of_lt_one hd hd₁).mul_right G
  have hb (n ω) : ‖f n ω‖ ≤ d ^ n * G := by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd n)]
    exact mul_le_mul_of_nonneg_left (hg _) (pow_nonneg hd n)
  have ht (ω) : Summable fun n => f n ω := .of_norm_bounded hs fun n => hb n ω
  have hm (n) : Measurable (f n) := measurable_const.mul ((measurable_of_countable g).comp
    ((P.path_adapted h n).mono ((pastDraws H S).le n) le_rfl))
  have hu (ω) : ‖∑' n, f n ω‖ ≤ G / (1-d) := by
    apply (norm_tsum_le_tsum_norm (ht ω).norm).trans
    apply ((ht ω).norm.tsum_le_tsum (fun n => hb n ω) hs).trans
    rw [tsum_mul_right, tsum_geometric_of_lt_one hd hd₁, div_eq_mul_inv, mul_comm]
  refine ⟨Integrable.of_bound (Measurable.tsum hm).aestronglyMeasurable _
    (Eventually.of_forall hu), ?_, ?_⟩
  · simpa only [payoff, f, μ, Real.norm_eq_abs, probReal_univ, mul_one] using!
      norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hu)
  · have hsum := hasSum_integral_of_dominated_convergence (μ := μ) (F := f)
      (fun n _ => d ^ n * G) (fun n => (hm n).aestronglyMeasurable)
      (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall fun _ => hs)
      (integrable_const _) (Eventually.of_forall fun ω => (ht ω).hasSum)
    simpa only [payoff, f, μ, integral_const_mul] using! hsum

/-- Performance difference against any bounded potential: the expected discounted
Bellman residuals telescope, including when the history space is infinite. -/
theorem performance_difference (hd : 0 ≤ d) (hd₁ : d < 1) (h : H) (g v : H → ℝ) {G B : ℝ}
    (hg : ∀ i, |g i| ≤ G) (hb : ∀ i, |v i| ≤ B) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, d ^ k *
      ∫ ω, g (P.path h k ω) + d * rowDot (P.p (P.path h k ω)) (v ∘ P.next (P.path h k ω)) -
        v (P.path h k ω) ∂productLaw P.p P.prob) atTop (𝓝 (P.payoff d g h - v h)) := by
  let μ := productLaw P.p P.prob
  let W := fun n => d ^ n * ∫ ω, v (P.path h n ω) ∂μ
  have hW : Tendsto W atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => d^n * B)
    · intro n
      dsimp only [W]
      rw [norm_mul, Real.norm_eq_abs (d ^ n), abs_of_nonneg (pow_nonneg hd n)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd n)
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun ω => v (P.path h n ω)) (C := B) (Eventually.of_forall fun _ =>
          (Real.norm_eq_abs _).le.trans (hb _))
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd₁).mul_const B
  have ht := ((P.discounted_cost hd hd₁ h g hg).2.2.tendsto_sum_nat.add hW).sub
    (tendsto_const_nhds (x := v h))
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  have h0 : W 0 = v h := by simp [W, path]
  rw [add_sub_assoc, ← h0, ← Finset.sum_range_sub W, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hi : Integrable (fun ω => g (P.path h k ω) + d * rowDot (P.p (P.path h k ω))
      (v ∘ P.next (P.path h k ω))) (productLaw P.p P.prob) :=
    (P.path_integrable h k g hg).add ((P.path_integrable h k _
      (fun i => P.abs_mean_le i v hb)).const_mul d)
  rw [integral_sub hi (P.path_integrable h k v hb), integral_add (P.path_integrable h k g hg)
    ((P.path_integrable h k _ (fun i => P.abs_mean_le i v hb)).const_mul d), integral_const_mul,
    ← P.next_integral h k v hb]
  dsimp only [W, μ]
  rw [pow_succ]
  ring

/-- Opposite one-step Bellman inequalities give opposite bounds on the full payoff. -/
theorem payoff_comparison (hd : 0 ≤ d) (hd₁ : d < 1) (h : H) (g v : H → ℝ) {G B : ℝ}
    (hg : ∀ i, |g i| ≤ G) (hb : ∀ i, |v i| ≤ B) :
    ((∀ i, g i + d * rowDot (P.p i) (v ∘ P.next i) ≤ v i) → P.payoff d g h ≤ v h) ∧
    ((∀ i, v i ≤ g i + d * rowDot (P.p i) (v ∘ P.next i)) → v h ≤ P.payoff d g h) := by
  have ht := P.performance_difference hd hd₁ h g v hg hb
  constructor
  · intro hu
    apply sub_nonpos.mp (le_of_tendsto ht _)
    exact Eventually.of_forall fun _ => Finset.sum_nonpos fun _ _ =>
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hd _) (integral_nonpos fun _ => sub_nonpos.mpr (hu _))
  · intro hl
    apply sub_nonneg.mp (ge_of_tendsto ht _)
    exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (pow_nonneg hd _) (integral_nonneg fun _ => sub_nonneg.mpr (hl _))

end Process
end
end Lemmata.RL
