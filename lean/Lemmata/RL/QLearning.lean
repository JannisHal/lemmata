module

public import Lemmata.RL.Bellman
public import Lemmata.RL.Selection

@[expose] public section

namespace Lemmata.RL
open MeasureTheory Function Filter
open scoped Topology Classical
noncomputable section

/-- Sampling one coordinate of a value vector and subtracting the row mean. -/
theorem centered_row {S : Type*} [Fintype S] {p : StateValues S} (hp : IsProbabilityRow p)
    (v : StateValues S) (j : S) : |v j - rowDot p v| ≤ 2 * ‖v‖ := by
  have hm := abs_rowDot_le p v
  rw [rowL1_eq_one hp, one_mul] at hm
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (by simpa using norm_le_pi_norm v j) hm)

namespace MDP
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)

def target (q : QTable S A) (i : S × A) (j : S) := M.cost i + M.discount * greedyValues q j

/-- The probability row is used to analyze the target, not to evaluate it. -/
theorem target_mean (q : QTable S A) (i : S × A) :
    ∑ j, M.nominal i j * M.target q i j = M.backup.control q i := by
  simp only [target, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (M.nominal_prob i).2,
    one_mul, mul_left_comm (M.nominal i _) M.discount, ← Finset.mul_sum]
  rfl

def samples : FiniteOracle (S × A) S where
  p := M.nominal
  prob := M.nominal_prob
  target := M.target
  mean := M.backup.control
  mean_eq := M.target_mean
  growth := by
    have hd := M.discount_nonneg
    refine ⟨2 * M.discount, by positivity, fun q i j => ?_⟩
    change |M.cost i + M.discount * greedyValues q j -
      (M.cost i + M.discount * rowDot (M.nominal i) (greedyValues q))| ≤ _
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hd]
    have hb := centered_row (M.nominal_prob i) (greedyValues q) j
    linarith only [mul_le_mul_of_nonneg_left hb hd, mul_le_mul_of_nonneg_left
      (norm_greedyValues_le q) hd, hd]

lemma sample_drift (q : QTable S A) :
    ‖M.samples.mean q - M.backup.optimalQ‖ ≤ M.discount * ‖q - M.backup.optimalQ‖ := by
  have h := M.backup.control_contracts.2.dist_le_mul q M.backup.optimalQ
  rw [M.backup.optimalQ_fixed.eq, dist_eq_norm, dist_eq_norm] at h
  exact h

/-- State and policy guarantees for every late selector, without convergence of tie breaking. -/
theorem late_optimal [MeasurableSpace S] [MeasurableSingletonClass S] {q : ℕ → QTable S A}
    (hq : Tendsto q atTop (𝓝 M.backup.optimalQ)) :
    ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n) →
      M.costToGo π = greedyValues M.backup.optimalQ ∧ ∀ σ, M.costToGo π ≤ M.costToGo σ := by
  filter_upwards [eventually_greedy_limit hq] with n hn
  exact fun π hπ => M.optimal_cost (hn π hπ)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Synchronous Q-learning with arbitrary dependence between the draws in the same round. -/
theorem synchronous_q {X : ℕ → Ω → S × A → S} (hX : RowSampling μ ℱ M.nominal X)
    {a : ℕ → ℝ} (ha : RobbinsMonro a) (q₀ : QTable S A) : (
    let q := M.samples.run a q₀ X
    ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 M.backup.optimalQ) ∧
      ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) →
        M.costToGo π = greedyValues M.backup.optimalQ ∧ ∀ σ, M.costToGo π ≤ M.costToGo σ) := by
  filter_upwards [M.samples.ae_run_limit a q₀ hX ha M.backup.optimalQ M.discount_nonneg
    M.discount_lt_one M.sample_drift] with ω hw
  exact ⟨hw, M.late_optimal hw⟩

/-- Q-learning on one predictable state-action pair per round with local visit steps. -/
theorem asynchronous_q [MeasurableSpace A] [MeasurableSingletonClass A]
    {V : ℕ → Ω → S × A} {X : ℕ → Ω → S} (hX : VisitSampling μ ℱ M.nominal V X)
    {a : S × A → ℕ → ℝ} (ha : ∀ i, RobbinsMonro (a i))
    (hvis : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => visits V n ω i) atTop atTop) (q₀ : QTable S A) : (
    let q := M.samples.visitRun a q₀ V X
    ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 M.backup.optimalQ) ∧
      ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) →
        M.costToGo π = greedyValues M.backup.optimalQ ∧ ∀ σ, M.costToGo π ≤ M.costToGo σ) := by
  filter_upwards [M.samples.ae_visit_limit a q₀ hX ha hvis M.backup.optimalQ M.discount_nonneg
    M.discount_lt_one M.sample_drift] with ω hw
  exact ⟨hw, M.late_optimal hw⟩

end MDP
end
end Lemmata.RL
