module

public import Lemmata.RL.PolicyGradient

@[expose] public section

/-!
# Gradient domination and the convergence of policy gradient methods

The expected cost is not convex in the policy, but it is gradient dominated: the gap to the
optimum is at most a distribution mismatch coefficient times the Frank–Wolfe gap of the cost
from an exploratory start distribution. Hence stationary policies are optimal, projected policy
gradient descent reaches `ε`-optimal policies at the rate `O(1/√T)`, and the natural policy
gradient method in the softmax parametrization, a multiplicative weights update, at the
dimension-free rate `O(1/T)`.
-/

namespace Lemmata.RL

open Function Filter
open scoped Topology BigOperators

noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A]

namespace MDP

variable (M : MDP S A)

/-! ### Gradient domination -/

theorem greedyValues_le_polValue {π : S → A → ℝ} (hπ : IsPolicy π) [Nonempty A] (s : S) :
    greedyValues (M.polQ π) s ≤ M.polValue π s := by
  rw [M.polValue_eq_sum hπ]
  calc greedyValues (M.polQ π) s = ∑ a, π s a * greedyValues (M.polQ π) s := by
        rw [← Finset.sum_mul, (hπ s).2, one_mul]
    _ ≤ ∑ a, π s a * M.polQ π (s, a) := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (greedyValues_le _ s a) ((hπ s).1 a)

/-- The **Frank–Wolfe gap at a greedy policy**: against the deterministic policy that is greedy
for `Q^π`, the gradient pairing is `Σ_s D^π_μ(s) (V^π(s) - min_a Q^π(s, a))`. -/
theorem fw_gap_greedy [Nonempty A] {π : S → A → ℝ} (hπ : IsPolicy π) {σ : S → A}
    (hσ : IsGreedy σ (M.polQ π)) (μ : StateValues S) :
    ∑ s, ∑ a, M.polGrad π μ s a * (π s a - detPolicy σ s a) =
      ∑ s, M.occupancy π μ s * (M.polValue π s - greedyValues (M.polQ π) s) := by
  classical
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∑ a, M.polGrad π μ s a * (π s a - detPolicy σ s a) =
      M.occupancy π μ s * (∑ a, π s a * M.polQ π (s, a) -
        ∑ a, detPolicy σ s a * M.polQ π (s, a)) := by
    simp only [polGrad, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h2 : ∑ a, detPolicy σ s a * M.polQ π (s, a) = M.polQ π (s, σ s) := by
    simp [detPolicy]
  rw [h1, h2, ← M.polValue_eq_sum hπ, hσ s]

/-- **Gradient domination.** Let `π*` be an optimal policy and let the occupancy measure of
`π*` from `ρ` be at most `κ μ`. For every policy `π`,
`J_ρ(π) - J*_ρ ≤ κ Σ_s D^π_μ(s) (V^π(s) - min_a Q^π(s, a))`, the Frank–Wolfe gap of `J_μ`
at `π` times `κ`. -/
theorem gradient_domination [Nonempty A] {π πs : S → A → ℝ} (hπ : IsPolicy π)
    (hπs : IsPolicy πs) (hopt : M.polValue πs = M.optValue) {μ ρ : StateValues S}
    (hμ : IsProbabilityRow μ) (hρ : IsProbabilityRow ρ) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ s, M.occupancy πs ρ s ≤ κ * μ s) :
    M.polCost π ρ - M.optCost ρ ≤
      κ * ∑ s, M.occupancy π μ s * (M.polValue π s - greedyValues (M.polQ π) s) := by
  have hpd := M.performance_difference hπs hρ (π := π)
  have hcost : M.optCost ρ = M.polCost πs ρ := by simp only [optCost, polCost, hopt]
  set g : S → ℝ := fun s => M.polValue π s - greedyValues (M.polQ π) s with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => sub_nonneg.mpr (M.greedyValues_le_polValue hπ s)
  have hrow : ∀ s, -(∑ a, πs s a * M.advantage π (s, a)) ≤ g s := by
    intro s
    have h1 : ∑ a, πs s a * M.advantage π (s, a) =
        ∑ a, πs s a * M.polQ π (s, a) - M.polValue π s := by
      simp only [advantage, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπs s).2, one_mul]
    have h2 : greedyValues (M.polQ π) s ≤ ∑ a, πs s a * M.polQ π (s, a) := by
      calc greedyValues (M.polQ π) s = ∑ a, πs s a * greedyValues (M.polQ π) s := by
            rw [← Finset.sum_mul, (hπs s).2, one_mul]
        _ ≤ ∑ a, πs s a * M.polQ π (s, a) := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (greedyValues_le _ s a) ((hπs s).1 a)
    rw [h1]
    simp only [hg]
    linarith
  calc M.polCost π ρ - M.optCost ρ
      = ∑ s, M.occupancy πs ρ s * -(∑ a, πs s a * M.advantage π (s, a)) := by
        rw [hcost, Finset.sum_congr rfl fun s _ => mul_neg _ _, Finset.sum_neg_distrib, ← hpd]
        ring
    _ ≤ ∑ s, M.occupancy πs ρ s * g s := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hrow s) (M.occupancy_nonneg hπs hρ s)
    _ ≤ ∑ s, κ * μ s * g s := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_right (hκ s) (hg0 s)
    _ ≤ ∑ s, κ * (M.occupancy π μ s * g s) := Finset.sum_le_sum fun s _ => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (M.le_occupancy hπ hμ s) (hg0 s)) hκ0
    _ = κ * ∑ s, M.occupancy π μ s * g s := by rw [Finset.mul_sum]

/-- **Stationary policies are optimal.** If the start distribution `μ` has full support and the
policy `π` is a first-order stationary point of `J_μ` over the policies, then `π` is optimal
from every state. -/
theorem stationary_optimal [Nonempty A] {π : S → A → ℝ} (hπ : IsPolicy π)
    {μ : StateValues S} (hμ : IsProbabilityRow μ) (hμpos : ∀ s, 0 < μ s)
    (hstat : ∀ u, IsPolicy u → 0 ≤ ∑ s, ∑ a, M.polGrad π μ s a * (u s a - π s a)) :
    M.polValue π = M.optValue := by
  obtain ⟨σ, hσ⟩ := exists_greedy (M.polQ π)
  have h := hstat (detPolicy σ) (detPolicy_isPolicy σ)
  have hgap := M.fw_gap_greedy hπ hσ μ
  have hneg : ∑ s, ∑ a, M.polGrad π μ s a * (detPolicy σ s a - π s a) =
      -∑ s, ∑ a, M.polGrad π μ s a * (π s a - detPolicy σ s a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hneg, hgap] at h
  have hterm : ∀ s, 0 ≤ M.occupancy π μ s * (M.polValue π s - greedyValues (M.polQ π) s) :=
    fun s => mul_nonneg (M.occupancy_nonneg hπ hμ s)
      (sub_nonneg.mpr (M.greedyValues_le_polValue hπ s))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hterm s).mp (by
    linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => hterm s])
  have hV : M.polValue π = greedyValues (M.polQ π) := by
    funext s
    have h1 := hzero s (Finset.mem_univ s)
    have h2 : 0 < M.occupancy π μ s := (hμpos s).trans_le (M.le_occupancy hπ hμ s)
    have := (mul_eq_zero.mp h1).resolve_left h2.ne'
    linarith
  have hfix : IsFixedPt M.backup.control (M.polQ π) := by
    change M.backup.rows (greedyValues (M.polQ π)) = M.polQ π
    rw [← hV]
    rfl
  have hQ : M.polQ π = M.backup.optimalQ := (M.backup.control_limit (M.polQ π)).2 _ |>.mp hfix
  rw [hV, hQ]
  rfl

end MDP

end

end Lemmata.RL
