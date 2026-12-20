module

public import Lemmata.RLModelMismatch.Proof.Independent
public import Lemmata.RLModelMismatch.Proof.SampledSarsa
public import Lemmata.RLModelMismatch.Proof.Example
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace Lemmata.RLModelMismatch.ExplorationLoss
open MeasureTheory Filter
open Function (IsFixedPt)
open SignedExample (two nominal zeroRows support_zero)
open scoped Topology
noncomputable section

/-- At state zero, `false` exits for free to state one and `true` pays to stay.
At state one both actions stay, at costs zero and one. For each fixed exploration
rate δ the instance has discount 1/4 and the stay cost is δ/16. -/
def model (δ : ℝ) : Simulator (Fin 2) Bool where
  discount := 1/4
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => if i.2 then two (δ/16) 1 i.1 else 0
  nominal := fun i => nominal (if i.2 then i.1 else 1)
  nominal_prob := fun i => SignedExample.model.nominal_prob ((if i.2 then i.1 else 1), ())

def exactModel (δ : ℝ) : Uncertainty (model δ) where
  trueOffsets := fun _ => zeroRows
  proxyOffsets := fun _ => zeroRows
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    intro i p hp
    have he : p = 0 := hp
    rw [he, add_zero]
    exact (model δ).nominal_prob _

def stay (δ : ℝ) := δ * (3 + δ) / (6 * (6 + δ))

def limitTable (δ : ℝ) : QTable (Fin 2) Bool :=
  fun i => if i.2 then two (stay δ) (1 + δ/6) i.1 else δ/6

def selector : Fin 2 → Bool := fun i => decide (i = 0)

private lemma mismatch (δ) : (exactModel δ).MismatchBound 0 :=
  fun _ p hp => ⟨p, hp, by simp [rowL1]⟩

private lemma stay_lt {δ} (hd : 0 < δ) : stay δ < δ/6 := by
  unfold stay
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma greedy_limit {δ} (hd : 0 < δ) :
    greedyValues (limitTable δ) = two (stay δ) (δ/6) := by
  funext s
  obtain ⟨a, ha⟩ := exists_greedy_action (limitTable δ) s
  have h := greedyValues_le (limitTable δ) s (selector s)
  by_cases hs : s = 0
  · subst s
    refine le_antisymm h ?_
    rw [← ha]
    cases a <;> simp [limitTable, two, (stay_lt hd).le]
  · refine le_antisymm (by simpa [selector, limitTable, two, hs] using h) ?_
    rw [← ha]
    cases a <;> simp [limitTable, two, hs]

private lemma only_greedy {δ} (hd : 0 < δ) {π} (hπ : IsGreedy π (limitTable δ)) :
    π = selector := by
  funext s
  have h := hπ s
  rw [greedy_limit hd] at h
  cases ha : π s <;> rw [ha] at h <;> by_cases hs : s = 0 <;>
    simp [selector, limitTable, hs, two] at h ⊢
  exact (stay_lt hd).ne' h

private lemma mean_fixed {δ} (hd : 0 < δ) :
    IsFixedPt ((model δ).sarsaMean (exactModel δ).proxyOffsets δ) (limitTable δ) := by
  have h : 0 < 6 + δ := by positivity
  funext i
  obtain ⟨s,a⟩ := i
  rw [Simulator.sarsaMean, Pi.add_apply, Simulator.bellmanQ, Simulator.bellmanRows_apply]
  by_cases hs : s = 0 <;> cases a <;>
    norm_num [exactModel, model, support_zero, rowDot, Fin.sum_univ_two, nominal, two,
      explorationGap, greedy_limit hd, limitTable, hs, stay] <;> field_simp <;> ring

private lemma cost_min {δ} (hd : 0 < δ) : greedyValues (model δ).cost = 0 := by
  funext s
  refine le_antisymm (greedyValues_le _ _ false) ?_
  obtain ⟨a, ha⟩ := exists_greedy_action (model δ).cost s
  rw [← ha, Pi.zero_apply]
  by_cases hs : s = 0 <;> cases a <;> simp [model, two, hs]
  positivity

private lemma optimal {δ} (hd : 0 < δ) : (exactModel δ).robustQ = (model δ).cost := by
  symm
  apply (exactModel δ).true_q_contracting.fixedPoint_unique
  funext i
  simp [Simulator.bellmanQ, cost_min hd, Simulator.bellmanRows_apply, exactModel, support_zero, rowDot]

private lemma policy_value (δ) : (exactModel δ).policyValue selector = two (δ/12) 0 := by
  symm
  apply ((exactModel δ).true_policy_contracting selector).fixedPoint_unique
  funext s
  by_cases hs : s = 0 <;> norm_num [Simulator.bellmanPolicy, Simulator.bellmanRows_apply,
    exactModel, model, support_zero, rowDot, Fin.sum_univ_two, nominal, two, selector, hs]
  ring

/-- Unlike a common shift of both actions, exploration can reverse the strict
preference at the decision state. The resulting policy has positive relative
Q-error in Definition 3.1 although every uncertainty set is exact. -/
theorem policy_gap {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1) : (
    let C := exactModel δ
    C.beta = 0 ∧ C.robustQ = (model δ).cost ∧ ‖C.robustQ‖ = 1 ∧
    IsFixedPt ((model δ).sarsaMean C.proxyOffsets δ) (limitTable δ) ∧
    (∀ π, IsGreedy π (limitTable δ) ↔ π = selector) ∧
    C.policyValue selector 0 - greedyValues C.robustQ 0 = δ/12 ∧
    ‖C.policyQ selector - C.robustQ‖ = δ/48) := by
  refine ⟨(exactModel δ).beta_zero_iff.mpr (fun _ => rfl), optimal hd, ?_, mean_fixed hd,
    fun π => ⟨only_greedy hd, fun h => ?_⟩, ?_, ?_⟩
  · rw [optimal hd]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      rintro ⟨s,a⟩
      by_cases hs : s = 0 <;> cases a <;> norm_num [model, two, hs, abs_of_pos hd]
      linarith
    · simpa [model, two] using norm_le_pi_norm (model δ).cost (1, true)
  · subst π
    intro s
    rw [greedy_limit hd]
    by_cases hs : s = 0 <;> simp [limitTable, selector, two, hs]
  · rw [policy_value, optimal hd, cost_min hd]; simp [two]
  · have he (s : Fin 2) (a : Bool) :
        ((exactModel δ).policyQ selector - (exactModel δ).robustQ) (s,a) =
          if s = 0 ∧ a = true then δ/48 else 0 := by
      rw [Pi.sub_apply, Uncertainty.policyQ, policy_value, optimal hd, Simulator.bellmanRows_apply]
      by_cases hs : s = 0 <;> cases a <;> norm_num [exactModel, model, two, hs, rowDot,
        Fin.sum_univ_two, nominal, support_zero]
      ring
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      rintro ⟨s,a⟩
      rw [he, Real.norm_eq_abs]
      split
      · exact (abs_of_pos (by positivity)).le
      · rw [abs_zero]; positivity
    · simpa [he, abs_of_pos hd] using
        norm_le_pi_norm ((exactModel δ).policyQ selector - (exactModel δ).robustQ) (0, true)

/-- For every positive exploration rate, in the corresponding bounded-cost
instance all sufficiently late greedy policies incur this loss almost surely. -/
theorem sampled_policy_gap {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → Fin 2 × Bool → Fin 2 × Bool × Bool} {a : ℕ → ℝ}
    {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hX : RowSampling μ ℱ ((model δ).sarsaLaw δ) X) (ha : RobbinsMonro a)
    (q₀ : QTable (Fin 2) Bool) : (
    let C := exactModel δ
    let q := ((model δ).sarsaOracle C.proxyOffsets hd.le hd₁).run a q₀ X
    ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 (limitTable δ)) ∧
      ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → π = selector ∧
        C.policyValue π 0 - greedyValues C.robustQ 0 = δ/12 ∧ ‖C.policyQ π - C.robustQ‖ = δ/48) := by
  have hk : (model δ).discount * (1 + 0 + 2 * δ) < 1 := by
    change (1/4 : ℝ) * (1 + 0 + 2 * δ) < 1
    linarith
  obtain ⟨v, hv, _, ht⟩ := (exactModel δ).sampled_sarsa_limit hd.le hd₁ hX ha q₀ le_rfl (mismatch δ) hk
  obtain ⟨_, _, _, hf, hg, hl⟩ := policy_gap hd hd₁
  have hc := (exactModel δ).sarsa_contraction le_rfl (mismatch δ) hd.le hk
  have he := (hc.fixedPoint_unique hv).trans (hc.fixedPoint_unique hf).symm
  filter_upwards [ht] with ω hw
  refine ⟨he ▸ hw.1, ?_⟩
  filter_upwards [hw.2] with n hn
  intro π hπ
  have hp := (hg π).mp (he ▸ (hn π hπ).1)
  exact ⟨hp, hp.symm ▸ hl⟩

/-- A concrete counterexample with no sampling or step hypotheses left to supply:
independent draws, harmonic steps, and the zero initial table. -/
theorem independent_loss {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1) : (
    let C := exactModel δ
    let M := model δ
    let μ := productLaw (M.sarsaLaw δ) (M.sarsaLaw_prob hd.le hd₁)
    let q := (M.sarsaOracle C.proxyOffsets hd.le hd₁).run (fun n => 1 / (n + 1 : ℝ)) 0
      (fun n (ω : ℕ × (Fin 2 × Bool) → Fin 2 × Bool × Bool) i => ω (n,i))
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) →
      ‖C.policyQ π - C.robustQ‖ = δ/48 ∧ ‖C.policyQ π - C.robustQ‖ > 0) := by
  have ha : RobbinsMonro (fun n => 1 / (n + 1 : ℝ)) := by
    refine ⟨fun _ => by positivity, Real.tendsto_sum_range_one_div_nat_succ_atTop, ?_⟩
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa [div_pow] using hs
  have hX := (product_sampling _ ((model δ).sarsaLaw_prob hd.le hd₁)).2
  filter_upwards [sampled_policy_gap hd hd₁ hX ha 0] with ω hw
  filter_upwards [hw.2] with n hn
  intro π hπ
  have he := (hn π hπ).2.2
  exact ⟨he, he.symm ▸ (by positivity : 0 < δ/48)⟩

end
end Lemmata.RLModelMismatch.ExplorationLoss

namespace Lemmata.RLModelMismatch.Uncertainty
open MeasureTheory Filter

/-- At the example's fixed discount the worst-case relative Q-loss of a learned
selector is at most linear in δ, even with arbitrary exact uncertainty sets. -/
theorem sampled_exploration_upper {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : Simulator S A} (C : Uncertainty M) (hnear : C.MismatchBound 0) (hd : M.discount = 1/4)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : ℕ → Ω → S × A → S × Bool × A} {a : ℕ → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hX : RowSampling μ ℱ (M.sarsaLaw δ) X) (ha : RobbinsMonro a) (q₀ : QTable S A) : (
    let q := (M.sarsaOracle C.proxyOffsets hδ hδ₁).run a q₀ X
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) →
      ‖C.policyQ π - C.robustQ‖ ≤ δ / 2 * ‖C.robustQ‖) := by
  have hk : M.discount * (1 + 0 + 2 * δ) < 1 := by rw [hd]; linarith
  obtain ⟨_, _, _, ht⟩ := C.sampled_sarsa_limit hδ hδ₁ hX ha q₀ le_rfl hnear hk
  filter_upwards [ht] with ω hw
  filter_upwards [hw.2] with n hn
  intro π hπ
  apply (hn π hπ).2.trans
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hk), hd]
  linarith only [mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr hδ₁)) (norm_nonneg C.robustQ)]

end Lemmata.RLModelMismatch.Uncertainty
