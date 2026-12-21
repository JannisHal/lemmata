module

public import Lemmata.RL.PolicyConvergence

@[expose] public section

/-!
# The natural policy gradient method

In the softmax parametrization the natural policy gradient step with step size `η` is the
multiplicative weights update `π'(s, a) ∝ π(s, a) exp(-η A^π(s, a))` (written here for costs).
It improves the policy at every state, and the gap to the optimum after `T` steps is at most
`Σ_s D^{π*}_ρ(s) KL(π*(s) ‖ π₀(s))/(η T) + 2 ‖c‖/((1 - γ)² T)`; from the uniform policy the first
term is at most `log |A|/(η (1 - γ) T)`, independent of the number of states.
-/

namespace Lemmata.RL

open Function Filter
open scoped Topology BigOperators

noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A]

/-- The **Kullback–Leibler divergence** of two rows, `Σ_a p(a) log(p(a)/q(a))`. -/
def kl (p q : A → ℝ) : ℝ := ∑ a, p a * Real.log (p a / q a)

/-- **Gibbs' inequality**: `KL(p ‖ q) ≥ 0` for a probability row `p` and a positive probability
row `q`. -/
theorem kl_nonneg {p q : A → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q)
    (hqpos : ∀ a, 0 < q a) : 0 ≤ kl p q := by
  have hterm : ∀ a, p a - q a ≤ p a * Real.log (p a / q a) := by
    intro a
    rcases (hp.1 a).eq_or_lt with h | h
    · rw [← h]; simp [hqpos a |>.le]
    · have := Real.one_sub_inv_le_log_of_pos (div_pos h (hqpos a))
      rw [inv_div] at this
      have e : p a * (1 - q a / p a) = p a - q a := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left this h.le]
  calc (0 : ℝ) = ∑ a, (p a - q a) := by rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
    _ ≤ kl p q := Finset.sum_le_sum fun a _ => hterm a

/-- The divergence from the uniform row is at most `log |A|`. -/
theorem kl_uniform_le [Nonempty A] {p : A → ℝ} (hp : IsProbabilityRow p) :
    kl p (fun _ => 1 / Fintype.card A) ≤ Real.log (Fintype.card A) := by
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ a, p a * Real.log (p a / (1 / Fintype.card A)) ≤
      p a * Real.log (Fintype.card A) := by
    intro a
    rcases (hp.1 a).eq_or_lt with h | h
    · rw [← h]; simp
    · have hp1 : p a ≤ 1 := by
        rw [← hp.2]; exact Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)
      rw [div_div_eq_mul_div, div_one, Real.log_mul h.ne' hc.ne', mul_add]
      have : p a * Real.log (p a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h.le (Real.log_nonpos h.le hp1)
      linarith
  calc kl p (fun _ => 1 / Fintype.card A) ≤ ∑ a, p a * Real.log (Fintype.card A) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = Real.log (Fintype.card A) := by rw [← Finset.sum_mul, hp.2, one_mul]

namespace MDP

variable (M : MDP S A)

/-- The **normalizer** of the natural policy gradient step at `s`. -/
def npgNorm (η : ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑ b, π s b * Real.exp (-η * M.advantage π (s, b))

/-- The **natural policy gradient step** for costs in the softmax parametrization, the
multiplicative weights update `π'(s, a) = π(s, a) exp(-η A^π(s, a)) / Z(s)`. -/
def npgStep (η : ℝ) (π : S → A → ℝ) : S → A → ℝ :=
  fun s a => π s a * Real.exp (-η * M.advantage π (s, a)) / M.npgNorm η π s

theorem one_le_npgNorm {π : S → A → ℝ} (hπ : IsPolicy π) (η : ℝ) (s : S) :
    1 ≤ M.npgNorm η π s := by
  have h0 := M.sum_advantage hπ s
  calc (1 : ℝ) = ∑ b, π s b * (1 + -η * M.advantage π (s, b)) := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, (hπ s).2]
        have : ∑ b, π s b * (-η * M.advantage π (s, b)) = 0 := by
          simp only [mul_left_comm (π s _), ← Finset.mul_sum]
          rw [h0, mul_zero]
        rw [this, add_zero]
    _ ≤ M.npgNorm η π s := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _ |>.trans' (by linarith)) ((hπ s).1 b)

theorem npgStep_pos {π : S → A → ℝ} (hπ : IsPolicy π) (hpos : ∀ s a, 0 < π s a) (η : ℝ)
    (s : S) (a : A) : 0 < M.npgStep η π s a := by
  have := M.one_le_npgNorm hπ η s
  unfold npgStep
  have := hpos s a
  positivity

theorem npgStep_isPolicy {π : S → A → ℝ} (hπ : IsPolicy π) (hpos : ∀ s a, 0 < π s a)
    (η : ℝ) : IsPolicy (M.npgStep η π) := by
  intro s
  refine ⟨fun a => (M.npgStep_pos hπ hpos η s a).le, ?_⟩
  have hZ : 0 < M.npgNorm η π s := one_pos.trans_le (M.one_le_npgNorm hπ η s)
  simp only [npgStep, ← Finset.sum_div]
  exact div_self hZ.ne'

/-- The logarithmic form of the step: `log(π'(s, a)/π(s, a)) = -η A^π(s, a) - log Z(s)`. -/
theorem log_npgStep {π : S → A → ℝ} (hπ : IsPolicy π) (hpos : ∀ s a, 0 < π s a) (η : ℝ)
    (s : S) (a : A) :
    Real.log (M.npgStep η π s a / π s a) = -η * M.advantage π (s, a) - Real.log (M.npgNorm η π s) := by
  have hZ : 0 < M.npgNorm η π s := one_pos.trans_le (M.one_le_npgNorm hπ η s)
  have hp := hpos s a
  have e : M.npgStep η π s a / π s a = Real.exp (-η * M.advantage π (s, a)) / M.npgNorm η π s := by
    simp only [npgStep]
    field_simp
  rw [e, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- **One-step improvement**: `Σ_a π'(s, a) A^π(s, a) ≤ -(1/η) log Z(s) ≤ 0`. -/
theorem npg_improve_row {π : S → A → ℝ} (hπ : IsPolicy π) (hpos : ∀ s a, 0 < π s a) {η : ℝ}
    (hη : 0 < η) (s : S) :
    ∑ a, M.npgStep η π s a * M.advantage π (s, a) ≤ -(Real.log (M.npgNorm η π s) / η) := by
  have hkl := kl_nonneg ((M.npgStep_isPolicy hπ hpos η) s) (hπ s) (hpos s)
  have e : kl (M.npgStep η π s) (π s) =
      -η * ∑ a, M.npgStep η π s a * M.advantage π (s, a) - Real.log (M.npgNorm η π s) := by
    simp only [kl, M.log_npgStep hπ hpos η s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ((M.npgStep_isPolicy hπ hpos η) s).2, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [e] at hkl
  have h1 : (∑ a, M.npgStep η π s a * M.advantage π (s, a)) * η ≤
      -Real.log (M.npgNorm η π s) := by linarith
  calc ∑ a, M.npgStep η π s a * M.advantage π (s, a)
      = (∑ a, M.npgStep η π s a * M.advantage π (s, a)) * η / η := by field_simp
    _ ≤ -Real.log (M.npgNorm η π s) / η := div_le_div_of_nonneg_right h1 hη.le
    _ = -(Real.log (M.npgNorm η π s) / η) := by ring

/-- **The step does not increase the cost**, from every start distribution `ν`:
`J_ν(π') - J_ν(π) ≤ -(1/η) Σ_s ν(s) log Z(s) ≤ 0`. -/
theorem npg_improve {π : S → A → ℝ} (hπ : IsPolicy π) (hpos : ∀ s a, 0 < π s a) {η : ℝ}
    (hη : 0 < η) {ν : StateValues S} (hν : IsProbabilityRow ν) :
    M.polCost (M.npgStep η π) ν - M.polCost π ν ≤
      -(∑ s, ν s * Real.log (M.npgNorm η π s)) / η := by
  have hπ' := M.npgStep_isPolicy hπ hpos η
  rw [M.performance_difference hπ' hν]
  have hlog : ∀ s, 0 ≤ Real.log (M.npgNorm η π s) := fun s =>
    Real.log_nonneg (M.one_le_npgNorm hπ η s)
  calc ∑ s, M.occupancy (M.npgStep η π) ν s * ∑ a, M.npgStep η π s a * M.advantage π (s, a)
      ≤ ∑ s, M.occupancy (M.npgStep η π) ν s * -(Real.log (M.npgNorm η π s) / η) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (M.npg_improve_row hπ hpos hη s)
          (M.occupancy_nonneg hπ' hν s)
    _ ≤ ∑ s, ν s * -(Real.log (M.npgNorm η π s) / η) := Finset.sum_le_sum fun s _ => by
        have h1 := M.le_occupancy hπ' hν s
        have h2 : -(Real.log (M.npgNorm η π s) / η) ≤ 0 := by
          have := div_nonneg (hlog s) hη.le
          linarith
        nlinarith
    _ = -(∑ s, ν s * Real.log (M.npgNorm η π s)) / η := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring

/-- **The comparison with an optimal policy** through the divergences:
`Σ_a π*(s, a) A^π(s, a) = -(KL(π* ‖ π) - KL(π* ‖ π'))/η - log Z(s)/η`. -/
theorem npg_compare_row {π : S → A → ℝ} (hπ : IsPolicy π) (hpos : ∀ s a, 0 < π s a) {η : ℝ}
    (hη : 0 < η) {πs : S → A → ℝ} (hπs : IsPolicy πs) (s : S) :
    ∑ a, πs s a * M.advantage π (s, a) =
      -(kl (πs s) (π s) - kl (πs s) (M.npgStep η π s)) / η -
        Real.log (M.npgNorm η π s) / η := by
  have hterm : ∀ a, πs s a * Real.log (πs s a / π s a) -
      πs s a * Real.log (πs s a / M.npgStep η π s a) =
      πs s a * (-η * M.advantage π (s, a) - Real.log (M.npgNorm η π s)) := by
    intro a
    rw [← M.log_npgStep hπ hpos η s a]
    rcases ((hπs s).1 a).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := hpos s a
      have h2 := M.npgStep_pos hπ hpos η s a
      rw [Real.log_div h.ne' h1.ne', Real.log_div h.ne' h2.ne', Real.log_div h2.ne' h1.ne']
      ring
  have hsum : kl (πs s) (π s) - kl (πs s) (M.npgStep η π s) =
      -η * ∑ a, πs s a * M.advantage π (s, a) - Real.log (M.npgNorm η π s) := by
    unfold kl
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun a _ => hterm a]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπs s).2, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsum]
  field_simp
  ring

/-- **The rate of the natural policy gradient method.** Let `πₜ₊₁ = npgStep η πₜ` from a
positive policy `π₀`, `η > 0`, and let `π*` be optimal. For every probability row `ρ` and
`T ≥ 1`,
`J_ρ(π_T) - J*_ρ ≤ Σ_s D^{π*}_ρ(s) KL(π*(s) ‖ π₀(s)) / (η T) + 2 ‖c‖ / ((1 - γ)² T)`. -/
theorem npg_rate [Nonempty A] {η : ℝ} (hη : 0 < η) {π : ℕ → S → A → ℝ} (h0 : IsPolicy (π 0))
    (hpos0 : ∀ s a, 0 < π 0 s a) (hstep : ∀ t, π (t + 1) = M.npgStep η (π t))
    {ρ : StateValues S} (hρ : IsProbabilityRow ρ) {πs : S → A → ℝ} (hπs : IsPolicy πs)
    (hopt : M.polValue πs = M.optValue) {T : ℕ} (hT : 0 < T) :
    M.polCost (π T) ρ - M.optCost ρ ≤
      (∑ s, M.occupancy πs ρ s * kl (πs s) (π 0 s)) / (η * T) +
        2 * ‖M.cost‖ / ((1 - M.discount) ^ 2 * T) := by
  have hγ := M.discount_lt_one
  have hγ0 := M.discount_nonneg
  -- policies and positivity along the run
  have hrun : ∀ t, IsPolicy (π t) ∧ ∀ s a, 0 < π t s a := by
    intro t
    induction t with
    | zero => exact ⟨h0, hpos0⟩
    | succ t ih =>
      rw [hstep t]
      exact ⟨M.npgStep_isPolicy ih.1 ih.2 η, M.npgStep_pos ih.1 ih.2 η⟩
  set D := M.occupancy πs ρ with hD
  have hD0 : ∀ s, 0 ≤ D s := M.occupancy_nonneg hπs hρ
  have hmass := M.occupancy_mass hπs hρ
  -- the weighted start distribution `ν = (1 - γ) D`
  set ν : StateValues S := fun s => (1 - M.discount) * D s with hν
  have hνp : IsProbabilityRow ν := by
    refine ⟨fun s => mul_nonneg (by linarith) (hD0 s), ?_⟩
    rw [← Finset.mul_sum, hmass]
    field_simp
  set kl_t : ℕ → ℝ := fun t => ∑ s, D s * kl (πs s) (π t s) with hkl
  set Jν : ℕ → ℝ := fun t => M.polCost (π t) ν with hJν
  -- one step of the comparison
  have hone : ∀ t, M.polCost (π t) ρ - M.optCost ρ ≤
      (kl_t t - kl_t (t + 1)) / η + (Jν t - Jν (t + 1)) / (1 - M.discount) := by
    intro t
    obtain ⟨hπt, hpt⟩ := hrun t
    have hpd := M.performance_difference hπs hρ (π := π t)
    have hcost : M.optCost ρ = M.polCost πs ρ := by simp only [optCost, polCost, hopt]
    have hrow := fun s => M.npg_compare_row hπt hpt hη hπs s
    have h1 : M.polCost (π t) ρ - M.optCost ρ =
        (kl_t t - kl_t (t + 1)) / η + (∑ s, D s * Real.log (M.npgNorm η (π t) s)) / η := by
      have e1 : M.polCost (π t) ρ - M.optCost ρ = -(M.polCost πs ρ - M.polCost (π t) ρ) := by
        rw [hcost]; ring
      rw [e1, hpd]
      simp only [hrow, hkl, hstep t]
      rw [← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      field_simp
      ring
    have h2 := M.npg_improve hπt hpt hη hνp
    rw [← hstep t] at h2
    have h3 : (∑ s, D s * Real.log (M.npgNorm η (π t) s)) / η ≤
        (Jν t - Jν (t + 1)) / (1 - M.discount) := by
      have e : ∑ s, ν s * Real.log (M.npgNorm η (π t) s) =
          (1 - M.discount) * ∑ s, D s * Real.log (M.npgNorm η (π t) s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hν]
        ring
      rw [e] at h2
      simp only [hJν]
      rw [div_le_div_iff₀ hη (by linarith)]
      have h4 : (1 - M.discount) * ∑ s, D s * Real.log (M.npgNorm η (π t) s) ≤
          η * (M.polCost (π t) ν - M.polCost (π (t + 1)) ν) := by
        have := mul_le_mul_of_nonneg_left h2 hη.le
        rw [mul_div_cancel₀ _ hη.ne'] at this
        linarith
      nlinarith
    rw [h1]
    linarith
  -- monotonicity from `ρ`
  have hmono : ∀ t, M.polCost (π (t + 1)) ρ ≤ M.polCost (π t) ρ := by
    intro t
    obtain ⟨hπt, hpt⟩ := hrun t
    have h := M.npg_improve hπt hpt hη hρ
    rw [← hstep t] at h
    have : 0 ≤ (∑ s, ρ s * Real.log (M.npgNorm η (π t) s)) / η :=
      div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (hρ.1 s)
        (Real.log_nonneg (M.one_le_npgNorm hπt η s))) hη.le
    linarith [neg_div η (∑ s, ρ s * Real.log (M.npgNorm η (π t) s))]
  have hdown : ∀ k t, M.polCost (π (t + k)) ρ ≤ M.polCost (π t) ρ := by
    intro k
    induction k with
    | zero => intro t; exact le_rfl
    | succ k ih => intro t; exact (hmono (t + k)).trans (ih t)
  have hlast : ∀ t ≤ T, M.polCost (π T) ρ ≤ M.polCost (π t) ρ := by
    intro t ht
    have := hdown (T - t) t
    rwa [Nat.add_sub_cancel' ht] at this
  -- summing
  have hsum : ∀ n, ∑ t ∈ Finset.range n, (M.polCost (π t) ρ - M.optCost ρ) ≤
      (kl_t 0 - kl_t n) / η + (Jν 0 - Jν n) / (1 - M.discount) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hone n
      have e1 : (kl_t 0 - kl_t (n + 1)) / η = (kl_t 0 - kl_t n) / η + (kl_t n - kl_t (n + 1)) / η := by
        ring
      have e2 : (Jν 0 - Jν (n + 1)) / (1 - M.discount) =
          (Jν 0 - Jν n) / (1 - M.discount) + (Jν n - Jν (n + 1)) / (1 - M.discount) := by ring
      rw [e1, e2]
      linarith
  have hS := hsum T
  -- the final divergence is nonnegative, the costs are bounded
  have hklT : 0 ≤ kl_t T := Finset.sum_nonneg fun s _ =>
    mul_nonneg (hD0 s) (kl_nonneg (hπs s) ((hrun T).1 s) ((hrun T).2 s))
  have hJbound : Jν 0 - Jν T ≤ 2 * ‖M.cost‖ / (1 - M.discount) := by
    simp only [hJν, polCost]
    have hb : ∀ t, |rowDot ν (M.polValue (π t))| ≤ ‖M.cost‖ / (1 - M.discount) := by
      intro t
      have := abs_rowDot_le ν (M.polValue (π t))
      rw [rowL1_eq_one hνp, one_mul] at this
      exact this.trans (M.polValue_norm_le (hrun t).1)
    have h1 := hb 0
    have h2 := hb T
    rw [abs_le] at h1 h2
    have e : 2 * ‖M.cost‖ / (1 - M.discount) = ‖M.cost‖ / (1 - M.discount) +
        ‖M.cost‖ / (1 - M.discount) := by ring
    linarith
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlow : (T : ℝ) * (M.polCost (π T) ρ - M.optCost ρ) ≤
      ∑ t ∈ Finset.range T, (M.polCost (π t) ρ - M.optCost ρ) := by
    calc (T : ℝ) * (M.polCost (π T) ρ - M.optCost ρ)
        = ∑ t ∈ Finset.range T, (M.polCost (π T) ρ - M.optCost ρ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t ht => by
          have := hlast t (Finset.mem_range.mp ht).le
          linarith
  have hfin : (T : ℝ) * (M.polCost (π T) ρ - M.optCost ρ) ≤
      kl_t 0 / η + 2 * ‖M.cost‖ / (1 - M.discount) ^ 2 := by
    have h1 : (kl_t 0 - kl_t T) / η ≤ kl_t 0 / η := by
      rw [div_le_div_iff_of_pos_right hη]; linarith
    have h2 : (Jν 0 - Jν T) / (1 - M.discount) ≤ 2 * ‖M.cost‖ / (1 - M.discount) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have e : 2 * ‖M.cost‖ / (1 - M.discount) ^ 2 * (1 - M.discount) =
          2 * ‖M.cost‖ / (1 - M.discount) := by
        field_simp
      rw [e]
      exact hJbound
    linarith
  have e : (∑ s, M.occupancy πs ρ s * kl (πs s) (π 0 s)) / (η * T) +
      2 * ‖M.cost‖ / ((1 - M.discount) ^ 2 * T) =
      (kl_t 0 / η + 2 * ‖M.cost‖ / (1 - M.discount) ^ 2) / T := by
    simp only [hkl, hD]
    field_simp
  rw [e, le_div_iff₀ hT']
  linarith

/-- **The rate from the uniform policy**: with `π₀(s, a) = 1/|A|`,
`J_ρ(π_T) - J*_ρ ≤ log |A| / (η (1 - γ) T) + 2 ‖c‖ / ((1 - γ)² T)`, independent of the number of
states. -/
theorem npg_rate_uniform [Nonempty A] {η : ℝ} (hη : 0 < η) {π : ℕ → S → A → ℝ}
    (h0 : π 0 = fun _ _ => 1 / (Fintype.card A : ℝ)) (hstep : ∀ t, π (t + 1) = M.npgStep η (π t))
    {ρ : StateValues S} (hρ : IsProbabilityRow ρ) {πs : S → A → ℝ} (hπs : IsPolicy πs)
    (hopt : M.polValue πs = M.optValue) {T : ℕ} (hT : 0 < T) :
    M.polCost (π T) ρ - M.optCost ρ ≤
      Real.log (Fintype.card A) / (η * (1 - M.discount) * T) +
        2 * ‖M.cost‖ / ((1 - M.discount) ^ 2 * T) := by
  have hγ := M.discount_lt_one
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hu : IsPolicy (π 0) := by
    rw [h0]
    intro s
    refine ⟨fun a => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hpos : ∀ s a, 0 < π 0 s a := by rw [h0]; intro s a; positivity
  have h := M.npg_rate hη hu hpos hstep hρ hπs hopt hT
  have hkl : ∑ s, M.occupancy πs ρ s * kl (πs s) (π 0 s) ≤
      Real.log (Fintype.card A) / (1 - M.discount) := by
    calc ∑ s, M.occupancy πs ρ s * kl (πs s) (π 0 s)
        ≤ ∑ s, M.occupancy πs ρ s * Real.log (Fintype.card A) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
            (M.occupancy_nonneg hπs hρ s)
          rw [h0]
          exact kl_uniform_le (hπs s)
      _ = Real.log (Fintype.card A) / (1 - M.discount) := by
          rw [← Finset.sum_mul, M.occupancy_mass hπs hρ]
          ring
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2 : (∑ s, M.occupancy πs ρ s * kl (πs s) (π 0 s)) / (η * T) ≤
      Real.log (Fintype.card A) / (η * (1 - M.discount) * T) := by
    calc (∑ s, M.occupancy πs ρ s * kl (πs s) (π 0 s)) / (η * T)
        ≤ (Real.log (Fintype.card A) / (1 - M.discount)) / (η * T) :=
          div_le_div_of_nonneg_right hkl (by positivity)
      _ = Real.log (Fintype.card A) / (η * (1 - M.discount) * T) := by
          field_simp
  linarith

end MDP

end

end Lemmata.RL
