module

public import Lemmata.RLModelMismatch.Proof.SampledQ
public import Lemmata.RLModelMismatch.Proof.Sarsa

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology
noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

namespace Simulator
variable (M : Simulator S A) (U : S × A → RowSet S)

/-- Next state, exploration coin and a uniform action proposal. A false coin
uses the greedy continuation value so no tie-breaking rule is needed. -/
def sarsaLaw (δ : ℝ) (i : S × A) (x : S × Bool × A) : ℝ :=
  M.nominal i x.1 * (if x.2.1 then δ else 1 - δ) / Fintype.card A

def sarsaObservation (q : QTable S A) (i : S × A) (x : S × Bool × A) : ℝ :=
  if x.2.1 then M.sarsaTarget U q i x.1 x.2.2 else M.sampleTarget U q i x.1

private lemma law_sum (δ : ℝ) (i : S × A) (f : S → A → ℝ) (g : S → ℝ) :
    (∑ x, M.sarsaLaw δ i x * (if x.2.1 then f x.1 x.2.2 else g x.1)) =
      ∑ j, M.nominal i j * ((1 - δ) * g j + δ * ((∑ a, f j a) / Fintype.card A)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sarsaLaw, Bool.false_eq_true,
    ite_true, ite_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma sarsaLaw_prob {δ : ℝ} (hd : 0 ≤ δ) (hd₁ : δ ≤ 1) (i : S × A) :
    IsProbabilityRow (M.sarsaLaw δ i) := by
  constructor
  · intro x
    exact div_nonneg (mul_nonneg ((M.nominal_prob i).1 x.1)
      (by split; exact hd; exact sub_nonneg.mpr hd₁)) (by positivity)
  · have he := M.law_sum δ i (fun _ _ => 1) (fun _ => 1)
    have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
    simpa [hn, (M.nominal_prob i).2] using he

lemma sarsaObservation_mean (δ : ℝ) (q : QTable S A) (i : S × A) :
    ∑ x, M.sarsaLaw δ i x * M.sarsaObservation U q i x = M.sarsaMean U δ q i := by
  obtain ⟨π, hπ⟩ := exists_greedy q
  have he (j) : M.sampleTarget U q i j = M.sarsaTarget U q i j (π j) := by
    rw [sampleTarget, sarsaTarget, hπ j]
  unfold sarsaObservation
  rw [M.law_sum, ← M.sarsa_mean_eq U δ q i hπ]
  simp_rw [he]

/-- Centering removes the confidence term also for the joint state/action sample. -/
theorem sarsa_centered_bound {δ : ℝ} (hd : 0 ≤ δ) (hd₁ : δ ≤ 1) (q : QTable S A)
    (i : S × A) (x : S × Bool × A) :
    |M.sarsaObservation U q i x - M.sarsaMean U δ q i| ≤ 2 * M.discount * ‖q‖ := by
  let r := M.cost i + M.discount * (U i).support (greedyValues q)
  have ht (y) : |M.sarsaObservation U q i y - r| ≤ M.discount * ‖q‖ := by
    unfold sarsaObservation
    split
    · rw [sarsaTarget, show M.cost i + M.discount * ((U i).support (greedyValues q) + q (y.1, y.2.2)) - r =
        M.discount * q (y.1, y.2.2) by unfold r; ring, abs_mul, abs_of_nonneg M.discount_nonneg]
      apply mul_le_mul_of_nonneg_left _ M.discount_nonneg
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm q (y.1, y.2.2)
    · rw [sampleTarget, show M.cost i + M.discount * ((U i).support (greedyValues q) + greedyValues q y.1) - r =
        M.discount * greedyValues q y.1 by unfold r; ring, abs_mul, abs_of_nonneg M.discount_nonneg]
      apply mul_le_mul_of_nonneg_left _ M.discount_nonneg
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (greedyValues q) y.1).trans (norm_greedyValues_le q)
  have hp := M.sarsaLaw_prob hd hd₁ i
  have hm : |M.sarsaMean U δ q i - r| ≤ M.discount * ‖q‖ := by
    rw [← M.sarsaObservation_mean]
    calc
      _ = |∑ y, M.sarsaLaw δ i y * (M.sarsaObservation U q i y - r)| := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
      _ ≤ ∑ y, M.sarsaLaw δ i y * (M.discount * ‖q‖) := by
        apply (Finset.abs_sum_le_sum_abs ..).trans
        apply Finset.sum_le_sum
        intro y _
        rw [abs_mul, abs_of_nonneg (hp.1 _)]
        exact mul_le_mul_of_nonneg_left (ht y) (hp.1 y)
      _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
  rw [abs_le] at hm ⊢
  obtain ⟨h₁, h₂⟩ := abs_le.mp (ht x)
  constructor <;> linarith

def sarsaOracle {δ : ℝ} (hd : 0 ≤ δ) (hd₁ : δ ≤ 1) : FiniteOracle (S × A) (S × Bool × A) where
  p := M.sarsaLaw δ
  prob := M.sarsaLaw_prob hd hd₁
  target := M.sarsaObservation U
  mean := M.sarsaMean U δ
  mean_eq := M.sarsaObservation_mean U δ
  growth := by
    have h := M.discount_nonneg
    refine ⟨2 * M.discount, by positivity, fun q i x => (M.sarsa_centered_bound U hd hd₁ q i x).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

end Simulator

namespace Uncertainty
variable {M : Simulator S A} (C : Uncertainty M)
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  {X : ℕ → Ω → S × A → S × Bool × A} {a : ℕ → ℝ}

omit [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The correction for fixed exploration is independent of the update schedule. -/
lemma sarsa_limit_of_oracle (q : ℕ → Ω → QTable S A) {δ : ℝ} (hd : 0 ≤ δ)
    {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) (hk : M.discount * (1 + β + 2 * δ) < 1)
    (hlimit : ∀ v, (∀ x, ‖M.sarsaMean C.proxyOffsets δ x - v‖ ≤
      M.discount * (1 + β + 2 * δ) * ‖x - v‖) → ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v)) : (
    let e := M.discount * (β + 2 * δ) * ‖C.robustQ‖ / (1 - M.discount * (1 + β + 2 * δ))
    ∃ v, IsFixedPt (M.sarsaMean C.proxyOffsets δ) v ∧ ‖v - C.robustQ‖ ≤ e ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v) ∧
        ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → IsGreedy π v ∧
          ‖C.policyQ π - C.robustQ‖ ≤ M.discount * e) := by
  obtain ⟨v, hv, _, _, hpolicy⟩ := C.sarsa_mean_policy_limit hβ hnear hd hk
  have hl (q : QTable S A) : ‖M.sarsaMean C.proxyOffsets δ q - v‖ ≤
      M.discount * (1 + β + 2 * δ) * ‖q - v‖ := by
    have h := (C.sarsa_contraction hβ hnear hd hk).2.dist_le_mul q v
    rw [hv.eq, dist_eq_norm, dist_eq_norm] at h
    exact h
  have ht := hlimit v hl
  refine ⟨v, hv, (C.sarsa_bias hβ hnear hd hk hv).2, ?_⟩
  filter_upwards [ht] with ω hw
  refine ⟨hw, ?_⟩
  filter_upwards [eventually_greedy_limit hw] with n hn
  exact fun π hπ => ⟨hn π hπ, hpolicy π (hn π hπ)⟩

/-- Corrected sampled Corollary 3.6 with fixed exploration. The limiting table
is the exploratory fixed point, not the proxy optimum in general. -/
theorem sampled_sarsa_limit {δ : ℝ} (hd : 0 ≤ δ) (hd₁ : δ ≤ 1)
    (hX : RowSampling μ ℱ (M.sarsaLaw δ) X) (ha : RobbinsMonro a)
    (q₀ : QTable S A) {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hk : M.discount * (1 + β + 2 * δ) < 1) : (
    let q := (M.sarsaOracle C.proxyOffsets hd hd₁).run a q₀ X
    let e := M.discount * (β + 2 * δ) * ‖C.robustQ‖ / (1 - M.discount * (1 + β + 2 * δ))
    ∃ v, IsFixedPt (M.sarsaMean C.proxyOffsets δ) v ∧ ‖v - C.robustQ‖ ≤ e ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v) ∧
        ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → IsGreedy π v ∧
          ‖C.policyQ π - C.robustQ‖ ≤ M.discount * e) := by
  apply C.sarsa_limit_of_oracle ((M.sarsaOracle C.proxyOffsets hd hd₁).run a q₀ X) hd hβ hnear hk
  exact fun v => (M.sarsaOracle C.proxyOffsets hd hd₁).ae_run_limit a q₀ hX ha v
    (mul_nonneg M.discount_nonneg (by positivity)) hk

end Uncertainty

namespace SarsaExample

/-- The two actions share a single self-loop law; both offset sets are zero. -/
def exactModel (d : ℝ) (hd : 0 < d) (hd₁ : d < 1) : Uncertainty (model d hd hd₁) where
  trueOffsets := zeroOffsets
  proxyOffsets := zeroOffsets
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    intro i p hp
    have he : p = 0 := hp
    rw [he, add_zero]
    exact (model d hd hd₁).nominal_prob i

/-- A sampled counterexample at every positive exploration rate in the contraction
regime. Unlike the paired-path example, no particular coupling is used. -/
theorem sampled_shift {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Unit × Bool → Unit × Bool × Bool} {a : ℕ → ℝ}
    {d δ : ℝ} (hd : 0 < d) (hd₁ : d < 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hk : d * (1 + 2 * δ) < 1)
    (hX : RowSampling μ ℱ ((model d hd hd₁).sarsaLaw δ) X) (ha : RobbinsMonro a)
    (q₀ : QTable Unit Bool) : (
    let q := ((model d hd hd₁).sarsaOracle zeroOffsets hδ.le hδ₁).run a q₀ X
    let b := d * δ / (2 * (1 - d))
    ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 (table b)) ∧
      ¬Tendsto (fun n => q n ω) atTop (𝓝 (table 0))) := by
  let C := exactModel d hd hd₁
  have hn : C.MismatchBound 0 := fun _ p hp => ⟨p, hp, by simp [rowL1]⟩
  have hs : (model d hd hd₁).discount * (1 + 0 + 2 * δ) < 1 := by simpa [model] using hk
  obtain ⟨v, hv, _, ht⟩ := C.sampled_sarsa_limit hδ.le hδ₁ hX ha q₀ le_rfl hn hs
  obtain ⟨_, hne, _, hfixed⟩ := shifted_fixed_point hd hd₁ hδ
  have hc := C.sarsa_contraction le_rfl hn hδ.le hs
  have he := (hc.fixedPoint_unique hv).trans (hc.fixedPoint_unique hfixed).symm
  filter_upwards [ht] with ω hw
  refine ⟨he ▸ hw.1, fun h => ?_⟩
  have he' : v = table 0 := tendsto_nhds_unique hw.1 h
  exact hne (he' ▸ hv)

end SarsaExample
end
end Lemmata.RLModelMismatch
