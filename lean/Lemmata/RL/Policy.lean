module

public import Lemmata.RL.Bellman
public import Lemmata.RL.Rows
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Randomized policies, occupancy measures and the performance difference lemma

A randomized stationary policy chooses an action at each state from a probability row. Its value
is the fixed point of its evaluation operator, and its discounted occupancy measure from a start
distribution `ρ` is `D(s) = Σₜ γᵗ Pr(sₜ = s)`. The performance difference lemma compares two
policies through the occupancy measure of one and the advantages of the other.
-/

namespace Lemmata.RL

open Function Filter
open scoped Topology BigOperators

noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A]

/-- A **randomized stationary policy**: a probability row over the actions at each state. -/
def IsPolicy (π : S → A → ℝ) : Prop := ∀ s, IsProbabilityRow (π s)

open Classical in
/-- A deterministic policy as a randomized one. -/
def detPolicy (σ : S → A) : S → A → ℝ := fun s a => if a = σ s then 1 else 0

omit [Fintype S] in
theorem detPolicy_isPolicy (σ : S → A) : IsPolicy (detPolicy σ) := by
  classical
  intro s
  refine ⟨fun a => by unfold detPolicy; split_ifs <;> norm_num, ?_⟩
  simp [detPolicy]

namespace MDP

variable (M : MDP S A)

/-- The **evaluation operator** of a randomized policy:
`(T_π v)(s) = Σ_a π(s, a) (c(s, a) + γ Σ_{s'} P(s' | s, a) v(s'))`. -/
def polEval (π : S → A → ℝ) (v : StateValues S) : StateValues S :=
  fun s => ∑ a, π s a * M.backup.rows v (s, a)

/-- The **transition row** of a randomized policy: `P_π(s, s') = Σ_a π(s, a) P(s' | s, a)`. -/
def polRow (π : S → A → ℝ) (s s' : S) : ℝ := ∑ a, π s a * M.nominal (s, a) s'

/-- The **expected one-step cost** of a randomized policy. -/
def polCostRow (π : S → A → ℝ) (s : S) : ℝ := ∑ a, π s a * M.cost (s, a)

theorem polEval_apply (π : S → A → ℝ) (v : StateValues S) (s : S) :
    M.polEval π v s = M.polCostRow π s + M.discount * ∑ s', M.polRow π s s' * v s' := by
  simp only [polEval, polCostRow, polRow, backup, rowDot, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

theorem polRow_prob {π : S → A → ℝ} (hπ : IsPolicy π) (s : S) :
    IsProbabilityRow (M.polRow π s) := by
  refine ⟨fun s' => Finset.sum_nonneg fun a _ =>
    mul_nonneg ((hπ s).1 a) ((M.nominal_prob (s, a)).1 s'), ?_⟩
  simp only [polRow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (M.nominal_prob _).2, mul_one, (hπ s).2]

theorem polEval_contracts {π : S → A → ℝ} (hπ : IsPolicy π) :
    ContractingWith (⟨M.discount, M.discount_nonneg⟩ : NNReal) (M.polEval π) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg M.discount_nonneg (norm_nonneg _))).mpr
  intro s
  have hb := M.backup.bound v w
  change ‖M.backup.rows v - M.backup.rows w‖ ≤ M.discount * ‖v - w‖ at hb
  have key : |∑ a, π s a * (M.backup.rows v (s, a) - M.backup.rows w (s, a))| ≤
      ‖M.backup.rows v - M.backup.rows w‖ := by
    calc |∑ a, π s a * (M.backup.rows v (s, a) - M.backup.rows w (s, a))|
        ≤ ∑ a, |π s a * (M.backup.rows v (s, a) - M.backup.rows w (s, a))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, π s a * ‖M.backup.rows v - M.backup.rows w‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg ((hπ s).1 a)]
          refine mul_le_mul_of_nonneg_left ?_ ((hπ s).1 a)
          have := norm_le_pi_norm (M.backup.rows v - M.backup.rows w) (s, a)
          simpa [Real.norm_eq_abs] using this
      _ = ‖M.backup.rows v - M.backup.rows w‖ := by rw [← Finset.sum_mul, (hπ s).2, one_mul]
  have e : (M.polEval π v - M.polEval π w) s =
      ∑ a, π s a * (M.backup.rows v (s, a) - M.backup.rows w (s, a)) := by
    simp only [Pi.sub_apply, polEval, ← Finset.sum_sub_distrib, mul_sub]
  rw [Real.norm_eq_abs, e]
  exact key.trans hb

open Classical in
/-- The **value** of a randomized policy, the fixed point of its evaluation operator (zero if
`π` is not a policy). -/
def polValue (π : S → A → ℝ) : StateValues S :=
  if hπ : IsPolicy π then (M.polEval_contracts hπ).fixedPoint _ else 0

theorem polValue_fixed {π : S → A → ℝ} (hπ : IsPolicy π) :
    M.polEval π (M.polValue π) = M.polValue π := by
  have h := (M.polEval_contracts hπ).fixedPoint_isFixedPt
  simp only [polValue, hπ, dite_true]
  exact h

/-- The **action values** of a randomized policy: `Q^π(s, a) = c(s, a) + γ (P V^π)(s, a)`. -/
def polQ (π : S → A → ℝ) : QTable S A := M.backup.rows (M.polValue π)

/-- The **advantage** `A^π(s, a) = Q^π(s, a) - V^π(s)`. -/
def advantage (π : S → A → ℝ) (i : S × A) : ℝ := M.polQ π i - M.polValue π i.1

/-- The **expected discounted cost** of a policy from the start distribution `ρ`. -/
def polCost (π : S → A → ℝ) (ρ : StateValues S) : ℝ := rowDot ρ (M.polValue π)

theorem polValue_eq_sum {π : S → A → ℝ} (hπ : IsPolicy π) (s : S) :
    M.polValue π s = ∑ a, π s a * M.polQ π (s, a) := by
  conv_lhs => rw [← M.polValue_fixed hπ]
  rfl

theorem sum_advantage {π : S → A → ℝ} (hπ : IsPolicy π) (s : S) :
    ∑ a, π s a * M.advantage π (s, a) = 0 := by
  simp only [advantage, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ s).2, one_mul,
    ← M.polValue_eq_sum hπ, sub_self]

theorem polValue_norm_le {π : S → A → ℝ} (hπ : IsPolicy π) :
    ‖M.polValue π‖ ≤ ‖M.cost‖ / (1 - M.discount) := by
  have hγ := M.discount_lt_one
  have h0 := M.discount_nonneg
  rw [le_div_iff₀ (by linarith)]
  have hb : ∀ s, |M.polValue π s| ≤ ‖M.cost‖ + M.discount * ‖M.polValue π‖ := by
    intro s
    have hfix := congrFun (M.polValue_fixed hπ) s
    rw [M.polEval_apply] at hfix
    have h1 : |M.polCostRow π s| ≤ ‖M.cost‖ := by
      calc |M.polCostRow π s| ≤ ∑ a, |π s a * M.cost (s, a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, π s a * ‖M.cost‖ := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_of_nonneg ((hπ s).1 a)]
            exact mul_le_mul_of_nonneg_left (by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm M.cost (s, a)) ((hπ s).1 a)
        _ = ‖M.cost‖ := by rw [← Finset.sum_mul, (hπ s).2, one_mul]
    have h2 : |∑ s', M.polRow π s s' * M.polValue π s'| ≤ ‖M.polValue π‖ := by
      have := abs_rowDot_le (M.polRow π s) (M.polValue π)
      rwa [rowL1_eq_one (M.polRow_prob hπ s), one_mul] at this
    calc |M.polValue π s|
        = |M.polCostRow π s + M.discount * ∑ s', M.polRow π s s' * M.polValue π s'| := by
          rw [hfix]
      _ ≤ |M.polCostRow π s| + |M.discount * ∑ s', M.polRow π s s' * M.polValue π s'| :=
          abs_add_le _ _
      _ = |M.polCostRow π s| + M.discount * |∑ s', M.polRow π s s' * M.polValue π s'| := by
          rw [abs_mul, abs_of_nonneg h0]
      _ ≤ ‖M.cost‖ + M.discount * ‖M.polValue π‖ :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 h0)
  have hn : ‖M.polValue π‖ ≤ ‖M.cost‖ + M.discount * ‖M.polValue π‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s => by
      simpa [Real.norm_eq_abs] using hb s
  linarith

theorem polQ_norm_le {π : S → A → ℝ} (hπ : IsPolicy π) :
    ‖M.polQ π‖ ≤ ‖M.cost‖ / (1 - M.discount) := by
  have hγ := M.discount_lt_one
  have h0 := M.discount_nonneg
  have hv := M.polValue_norm_le hπ
  apply (pi_norm_le_iff_of_nonneg (by have := norm_nonneg M.cost; positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  simp only [polQ, backup]
  have h1 : |M.cost i| ≤ ‖M.cost‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm M.cost i
  have h2 : |rowDot (M.nominal i) (M.polValue π)| ≤ ‖M.polValue π‖ := by
    have := abs_rowDot_le (M.nominal i) (M.polValue π)
    rwa [rowL1_eq_one (M.nominal_prob i), one_mul] at this
  have e : ‖M.cost‖ / (1 - M.discount) = ‖M.cost‖ + M.discount * (‖M.cost‖ / (1 - M.discount)) := by
    field_simp
    ring
  calc |M.cost i + M.discount * rowDot (M.nominal i) (M.polValue π)|
      ≤ |M.cost i| + |M.discount * rowDot (M.nominal i) (M.polValue π)| := abs_add_le _ _
    _ = |M.cost i| + M.discount * |rowDot (M.nominal i) (M.polValue π)| := by
        rw [abs_mul, abs_of_nonneg h0]
    _ ≤ ‖M.cost‖ + M.discount * (‖M.cost‖ / (1 - M.discount)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left (h2.trans hv) h0)
    _ = _ := e.symm

/-! ### State distributions and the occupancy measure -/

/-- The **distribution of the state at time `t`**, `ρ P_πᵗ`. -/
def stateDist (π : S → A → ℝ) (ρ : StateValues S) : ℕ → StateValues S
  | 0 => ρ
  | t + 1 => fun s' => ∑ s, stateDist π ρ t s * M.polRow π s s'

theorem stateDist_prob {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) (t : ℕ) : IsProbabilityRow (M.stateDist π ρ t) := by
  induction t with
  | zero => exact hρ
  | succ t ih =>
    refine ⟨fun s' => Finset.sum_nonneg fun s _ =>
      mul_nonneg (ih.1 s) ((M.polRow_prob hπ s).1 s'), ?_⟩
    simp only [stateDist]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (M.polRow_prob hπ _).2, mul_one, ih.2]

theorem rowDot_stateDist_succ (π : S → A → ℝ) (ρ w : StateValues S) (t : ℕ) :
    rowDot (M.stateDist π ρ (t + 1)) w =
      rowDot (M.stateDist π ρ t) (fun s => ∑ s', M.polRow π s s' * w s') := by
  simp only [rowDot, stateDist, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- The **discounted occupancy measure** `D(s) = Σₜ γᵗ (ρ P_πᵗ)(s)`, of total mass
`1/(1 - γ)` for a probability row `ρ`. -/
def occupancy (π : S → A → ℝ) (ρ : StateValues S) (s : S) : ℝ :=
  ∑' t, M.discount ^ t * M.stateDist π ρ t s

theorem summable_occupancy {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) (s : S) :
    Summable fun t => M.discount ^ t * M.stateDist π ρ t s := by
  have hγ := M.discount_lt_one
  have h0 := M.discount_nonneg
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg h0 t)
    ((M.stateDist_prob hπ hρ t).1 s)) (fun t => ?_) (summable_geometric_of_lt_one h0 hγ)
  have h1 : M.stateDist π ρ t s ≤ 1 := by
    have hp := M.stateDist_prob hπ hρ t
    rw [← hp.2]
    exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ s)
  calc M.discount ^ t * M.stateDist π ρ t s ≤ M.discount ^ t * 1 :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 t)
    _ = M.discount ^ t := mul_one _

theorem summable_rowDot {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) (w : StateValues S) :
    Summable fun t => M.discount ^ t * rowDot (M.stateDist π ρ t) w := by
  have h := fun s => ((M.summable_occupancy hπ hρ s).mul_right (w s))
  have := summable_sum (s := Finset.univ) fun s _ => h s
  refine this.congr fun t => ?_
  simp only [rowDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem sum_occupancy_mul {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) (w : StateValues S) :
    ∑ s, M.occupancy π ρ s * w s = ∑' t, M.discount ^ t * rowDot (M.stateDist π ρ t) w := by
  have h := fun s => ((M.summable_occupancy hπ hρ s).mul_right (w s))
  simp only [occupancy, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun s _ => h s)]
  congr 1
  funext t
  simp only [rowDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem occupancy_nonneg {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) (s : S) : 0 ≤ M.occupancy π ρ s :=
  tsum_nonneg fun t => mul_nonneg (pow_nonneg M.discount_nonneg t)
    ((M.stateDist_prob hπ hρ t).1 s)

/-- The occupancy measure dominates the start distribution. -/
theorem le_occupancy {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) (s : S) : ρ s ≤ M.occupancy π ρ s := by
  have h := (M.summable_occupancy hπ hρ s)
  have h0 : M.discount ^ 0 * M.stateDist π ρ 0 s = ρ s := by simp [stateDist]
  rw [← h0, occupancy]
  exact h.le_tsum 0 fun t _ => mul_nonneg (pow_nonneg M.discount_nonneg t)
    ((M.stateDist_prob hπ hρ t).1 s)

/-- **The total mass of the occupancy measure** is `1/(1 - γ)`. -/
theorem occupancy_mass {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) : ∑ s, M.occupancy π ρ s = 1 / (1 - M.discount) := by
  have h := M.sum_occupancy_mul hπ hρ (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have e : ∀ t, M.discount ^ t * rowDot (M.stateDist π ρ t) (fun _ => 1) = M.discount ^ t := by
    intro t
    simp [rowDot, (M.stateDist_prob hπ hρ t).2]
  simp only [e]
  rw [tsum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one, one_div]

/-- **The occupancy equation**: `D = ρ + γ D P_π`. -/
theorem occupancy_fixed {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) (s' : S) :
    M.occupancy π ρ s' = ρ s' + M.discount * ∑ s, M.occupancy π ρ s * M.polRow π s s' := by
  have h := M.sum_occupancy_mul hπ hρ (fun s => M.polRow π s s')
  rw [h]
  have hs := M.summable_occupancy hπ hρ s'
  rw [occupancy, hs.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, stateDist]
  congr 1
  rw [← (M.summable_rowDot hπ hρ (fun s => M.polRow π s s')).tsum_mul_left M.discount]
  congr 1
  funext t
  simp only [rowDot, pow_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Telescoping along the occupancy measure**: for every `w`,
`Σ_s D(s) (γ (P_π w)(s) - w(s)) = -⟨ρ, w⟩`. -/
theorem occupancy_telescope {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S}
    (hρ : IsProbabilityRow ρ) (w : StateValues S) :
    ∑ s, M.occupancy π ρ s * (M.discount * ∑ s', M.polRow π s s' * w s' - w s) =
      -rowDot ρ w := by
  have hγ := M.discount_lt_one
  have h0 := M.discount_nonneg
  rw [M.sum_occupancy_mul hπ hρ]
  set a : ℕ → ℝ := fun t => M.discount ^ t * rowDot (M.stateDist π ρ t) w with ha
  have hterm : ∀ t, M.discount ^ t * rowDot (M.stateDist π ρ t)
      (fun s => M.discount * ∑ s', M.polRow π s s' * w s' - w s) = a (t + 1) - a t := by
    intro t
    simp only [ha]
    rw [M.rowDot_stateDist_succ, pow_succ]
    have e1 : rowDot (M.stateDist π ρ t)
        (fun s => M.discount * ∑ s', M.polRow π s s' * w s' - w s) =
        M.discount * rowDot (M.stateDist π ρ t) (fun s => ∑ s', M.polRow π s s' * w s') -
          rowDot (M.stateDist π ρ t) w := by
      simp only [rowDot, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      ring_nf
    rw [e1]
    ring
  simp only [hterm]
  -- the terms tend to zero
  have hbound : ∀ t, |a t| ≤ M.discount ^ t * ‖w‖ := by
    intro t
    simp only [ha, abs_mul, abs_of_nonneg (pow_nonneg h0 t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 t)
    have := abs_rowDot_le (M.stateDist π ρ t) w
    rwa [rowL1_eq_one (M.stateDist_prob hπ hρ t), one_mul] at this
  have hlim : Tendsto a atTop (𝓝 0) := by
    have hg : Tendsto (fun t => M.discount ^ t * ‖w‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hγ).mul_const ‖w‖
    exact squeeze_zero_norm (fun t => by simpa [Real.norm_eq_abs] using hbound t) hg
  have hsumm : Summable fun t => a (t + 1) - a t := by
    refine Summable.of_norm_bounded (g := fun t => 2 * ‖w‖ * M.discount ^ t)
      ((summable_geometric_of_lt_one h0 hγ).mul_left _) fun t => ?_
    rw [Real.norm_eq_abs]
    have h1 := hbound (t + 1)
    have h2 := hbound t
    have h3 : M.discount ^ (t + 1) ≤ M.discount ^ t := pow_le_pow_of_le_one h0 hγ.le (by omega)
    have hw := norm_nonneg w
    calc |a (t + 1) - a t| ≤ |a (t + 1)| + |a t| := abs_sub _ _
      _ ≤ M.discount ^ (t + 1) * ‖w‖ + M.discount ^ t * ‖w‖ := add_le_add h1 h2
      _ ≤ 2 * ‖w‖ * M.discount ^ t := by nlinarith
  have hsum : HasSum (fun t => a (t + 1) - a t) (-a 0) := by
    rw [hsumm.hasSum_iff_tendsto_nat]
    have e : (fun n => ∑ i ∈ Finset.range n, (a (i + 1) - a i)) = fun n => a n - a 0 := by
      funext n
      exact Finset.sum_range_sub a n
    rw [e]
    simpa using hlim.sub_const (a 0)
  rw [hsum.tsum_eq]
  simp [ha, stateDist]

/-- **The performance difference lemma** for randomized policies: from a probability row `ρ`,
`J(π') - J(π) = Σ_s D^{π'}(s) Σ_a π'(s, a) A^π(s, a)`. -/
theorem performance_difference {π π' : S → A → ℝ} (hπ' : IsPolicy π')
    {ρ : StateValues S} (hρ : IsProbabilityRow ρ) :
    M.polCost π' ρ - M.polCost π ρ =
      ∑ s, M.occupancy π' ρ s * ∑ a, π' s a * M.advantage π (s, a) := by
  have ht := M.occupancy_telescope hπ' hρ (M.polValue π' - M.polValue π)
  have hpt : ∀ s, M.discount * ∑ s', M.polRow π' s s' * (M.polValue π' - M.polValue π) s' -
      (M.polValue π' - M.polValue π) s = -∑ a, π' s a * M.advantage π (s, a) := by
    intro s
    have h1 := congrFun (M.polValue_fixed hπ') s
    rw [M.polEval_apply] at h1
    have h2 : ∑ a, π' s a * M.advantage π (s, a) =
        M.polCostRow π' s + M.discount * ∑ s', M.polRow π' s s' * M.polValue π s' -
          M.polValue π s := by
      have h3 := M.polEval_apply π' (M.polValue π) s
      simp only [polEval] at h3
      simp only [advantage, polQ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ' s).2,
        one_mul]
      rw [h3]
    rw [h2]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_sub]
    linarith
  simp only [hpt, mul_neg, Finset.sum_neg_distrib, neg_inj] at ht
  simp only [polCost]
  rw [← rowDot_sub_right, ← ht]

/-! ### Deterministic policies and optimality -/

theorem polEval_detPolicy (σ : S → A) : M.polEval (detPolicy σ) = M.backup.evaluate σ := by
  classical
  funext v s
  simp [polEval, detPolicy, Backup.evaluate]

/-- The value of a deterministic policy is its value as a randomized policy. -/
theorem polValue_detPolicy (σ : S → A) : M.polValue (detPolicy σ) = M.backup.value σ := by
  have h1 := M.polValue_fixed (detPolicy_isPolicy σ)
  rw [M.polEval_detPolicy] at h1
  exact (M.backup.evaluation_contracts σ).fixedPoint_unique h1 |>.trans rfl

variable [Nonempty A]

/-- The **optimal values** `V*(s) = min_a Q*(s, a)`. -/
def optValue : StateValues S := greedyValues M.backup.optimalQ

/-- **No randomized policy beats the optimal values.** -/
theorem optValue_le {π : S → A → ℝ} (hπ : IsPolicy π) : M.optValue ≤ M.polValue π := by
  have hq := M.backup.optimalQ_fixed
  apply le_fixed_of_le_map (M.polEval_contracts hπ) ?_ ?_ (M.polValue_fixed hπ)
  · intro v w hvw s
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (M.backup.mono hvw (s, a)) ((hπ s).1 a)
  · intro s
    have e : ∀ a, M.backup.rows M.optValue (s, a) = M.backup.optimalQ (s, a) := fun a =>
      (congrFun hq.eq (s, a))
    change M.optValue s ≤ ∑ a, π s a * M.backup.rows M.optValue (s, a)
    simp only [e]
    calc M.optValue s = ∑ a, π s a * M.optValue s := by rw [← Finset.sum_mul, (hπ s).2, one_mul]
      _ ≤ ∑ a, π s a * M.backup.optimalQ (s, a) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (greedyValues_le _ s a) ((hπ s).1 a)

/-- **An optimal policy exists**, a deterministic one that is greedy for `Q*`. -/
theorem exists_optimal_policy :
    ∃ π, IsPolicy π ∧ M.polValue π = M.optValue := by
  obtain ⟨σ, hσ⟩ := M.backup.greedy_optimal.1
  exact ⟨detPolicy σ, detPolicy_isPolicy σ, by
    rw [M.polValue_detPolicy, M.backup.greedy_optimal.2.2 σ hσ]; rfl⟩

/-- The **optimal expected cost** from the start distribution `ρ`. -/
def optCost (ρ : StateValues S) : ℝ := rowDot ρ M.optValue

theorem optCost_le {π : S → A → ℝ} (hπ : IsPolicy π) {ρ : StateValues S} (hρ : ∀ s, 0 ≤ ρ s) :
    M.optCost ρ ≤ M.polCost π ρ :=
  rowDot_mono_right hρ (M.optValue_le hπ)

end MDP

end

end Lemmata.RL
