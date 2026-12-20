module

public import Lemmata.RLModelMismatch.Proof.FiniteSampling
public import Lemmata.RLModelMismatch.Proof.Sampling

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology
noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- In a finite model, eventually *every* greedy selector of a converging sequence
is greedy at its limit. Ties at the limit need not be broken consistently. -/
theorem eventually_greedy_limit {q : ℕ → QTable S A} {u : QTable S A}
    (hq : Tendsto q atTop (𝓝 u)) :
    ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n) → IsGreedy π u := by
  have h : ∀ᶠ n in atTop, ∀ i j : S × A, u i < u j → q n i < q n j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hlt : u i < u j
    · exact (Tendsto.eventually_lt (tendsto_pi_nhds.mp hq i)
        (tendsto_pi_nhds.mp hq j) hlt).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ h' => (hlt h').elim
  filter_upwards [h] with n hn
  intro π hπ s
  apply le_antisymm _ (greedyValues_le u s _)
  obtain ⟨a, ha⟩ := exists_greedy_action u s
  rw [← ha]
  by_contra! hgt
  have hlt := hn (s,a) (s,π s) hgt
  rw [hπ s] at hlt
  exact (greedyValues_le (q n) s a).not_gt hlt

namespace Simulator
variable (M : Simulator S A) (U : S × A → RowSet S)

def qOracle : FiniteOracle (S × A) S where
  p := M.nominal
  prob := M.nominal_prob
  target := M.sampleTarget U
  mean := M.bellmanQ U
  mean_eq := M.sampleTarget_mean U
  growth := by
    have hd := M.discount_nonneg
    refine ⟨2 * M.discount, by positivity, fun q i j => (M.abs_centeredTarget_le U q i j).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- The actual synchronous recursion, with no row probabilities or fixed point
used to evaluate a sample update. -/
theorem sampled_q_step {Ω : Type*} (a : ℕ → ℝ) (q₀ : QTable S A) (X : ℕ → Ω → S × A → S) : (
    let q := (M.qOracle U).run a q₀ X
    (∀ ω, q 0 ω = q₀) ∧ ∀ n ω i, q (n+1) ω i = M.sampleUpdate U (a n) (q n ω) i (X n ω i)) := by
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

end Simulator

namespace Uncertainty
variable {M : Simulator S A} (C : Uncertainty M)
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} [MeasurableSpace S] [MeasurableSingletonClass S]
  {X : ℕ → Ω → S × A → S} {a : ℕ → ℝ}

omit [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The same contraction and policy comparison apply to either sampling schedule. -/
lemma q_limit_of_oracle (q : ℕ → Ω → QTable S A) {β : ℝ} (hβ : 0 ≤ β)
    (hnear : C.MismatchBound β) (hk : M.discount * (1 + β) < 1)
    (hlimit : ∀ v, (∀ x, ‖M.bellmanQ C.proxyOffsets x - v‖ ≤ M.discount * (1 + β) * ‖x - v‖) →
      ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v)) : (
    let v := C.proxyQ hβ hnear hk
    let e := M.discount * β * ‖C.robustQ‖ / (1 - M.discount * (1 + β))
    ‖v - C.robustQ‖ ≤ e ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → IsGreedy π v ∧
        ‖C.policyValue π - greedyValues C.robustQ‖ ≤ e ∧
        ‖C.policyQ π - C.robustQ‖ ≤ M.discount * e) := by
  let v := C.proxyQ hβ hnear hk
  have hv := C.proxyQ_fixed hβ hnear hk
  have he := C.proxy_bias hβ hnear hk C.robustQ_fixed hv
  have hl (q : QTable S A) : ‖M.bellmanQ C.proxyOffsets q - v‖ ≤
      M.discount * (1 + β) * ‖q - v‖ := by
    have h := (C.proxy_q_contracting hβ hnear hk).2.dist_le_mul q v
    rw [show M.bellmanQ C.proxyOffsets v = v from hv, dist_eq_norm, dist_eq_norm] at h
    exact h
  have ht := hlimit v hl
  refine ⟨he, ?_⟩
  filter_upwards [ht] with ω hw
  refine ⟨hw, ?_⟩
  filter_upwards [eventually_greedy_limit hw] with n hn
  intro π hπ
  have hg := hn π hπ
  obtain ⟨_, _, hval, hq⟩ := C.proxy_policy_guarantee hβ hnear hk C.robustQ_fixed hv hg
  exact ⟨hg, hval.trans he, hq⟩

/-- Theorem 3.3, synchronous samples with the correct conditional row laws.
The true policy guarantee applies to *all* greedy choices after a finite random time. -/
theorem sampled_q_limit (hX : RowSampling μ ℱ M.nominal X) (ha : RobbinsMonro a)
    (q₀ : QTable S A) {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hk : M.discount * (1 + β) < 1) : (
    let q := (M.qOracle C.proxyOffsets).run a q₀ X
    let v := C.proxyQ hβ hnear hk
    let e := M.discount * β * ‖C.robustQ‖ / (1 - M.discount * (1 + β))
    ‖v - C.robustQ‖ ≤ e ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → IsGreedy π v ∧
        ‖C.policyValue π - greedyValues C.robustQ‖ ≤ e ∧
        ‖C.policyQ π - C.robustQ‖ ≤ M.discount * e) := by
  apply C.q_limit_of_oracle ((M.qOracle C.proxyOffsets).run a q₀ X) hβ hnear hk
  exact fun v => (M.qOracle C.proxyOffsets).ae_run_limit a q₀ hX ha v
    (mul_nonneg M.discount_nonneg (by positivity)) hk

/-- With no mismatch the tables converge to the true optimum and every sufficiently
late greedy policy has exactly optimal value, even if the policies keep changing. -/
theorem sampled_q_exact (hX : RowSampling μ ℱ M.nominal X) (ha : RobbinsMonro a)
    (q₀ : QTable S A) (hnear : C.MismatchBound 0) : (
    let q := (M.qOracle C.proxyOffsets).run a q₀ X
    ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 C.robustQ) ∧
      ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → C.policyValue π = greedyValues C.robustQ) := by
  have hk : M.discount * (1 + 0) < 1 := by simpa using M.discount_lt_one
  obtain ⟨he, ht⟩ := C.sampled_q_limit hX ha q₀ le_rfl hnear hk
  have hv := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using he :
      ‖C.proxyQ le_rfl hnear hk - C.robustQ‖ ≤ 0))
  filter_upwards [ht] with ω hw
  refine ⟨hv ▸ hw.1, ?_⟩
  filter_upwards [hw.2] with n hn
  intro π hπ
  exact C.greedy_policy_value C.robustQ_fixed (hv ▸ (hn π hπ).1)

end Uncertainty
end
end Lemmata.RLModelMismatch
