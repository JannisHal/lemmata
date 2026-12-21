module

public import Lemmata.RL.NPG

@[expose] public section

/-!
# The natural policy gradient method with inexact advantages

The multiplicative weights step with an arbitrary table `q` in place of the advantage. If every
table `q_t` is within `ε` of the advantage of the current policy, the average gap over `T`
steps is at most the exact bound plus `2 ε/(1 - γ)²`. Since the step does not change when a
function of the state is added to `q`, the same holds for tables within `ε` of the action values.
-/

namespace Lemmata.RL

open Function Filter
open scoped Topology BigOperators

noncomputable section

variable {S A : Type*} [Fintype A]

/-- The **normalizer** of the multiplicative weights step with the table `q` at `s`. -/
def mwNorm (η : ℝ) (π : S → A → ℝ) (q : QTable S A) (s : S) : ℝ :=
  ∑ b, π s b * Real.exp (-η * q (s, b))

/-- The **multiplicative weights step** with an arbitrary table `q`:
`π'(s, a) = π(s, a) exp(-η q(s, a)) / Z(s)`. With `q` the advantage of `π` it is the natural
policy gradient step. -/
def mwStep (η : ℝ) (π : S → A → ℝ) (q : QTable S A) : S → A → ℝ :=
  fun s a => π s a * Real.exp (-η * q (s, a)) / mwNorm η π q s

theorem mwNorm_pos [Nonempty A] {π : S → A → ℝ} (hpos : ∀ s a, 0 < π s a) (η : ℝ)
    (q : QTable S A) (s : S) : 0 < mwNorm η π q s :=
  Finset.sum_pos (fun b _ => mul_pos (hpos s b) (Real.exp_pos _)) Finset.univ_nonempty

theorem mwStep_pos [Nonempty A] {π : S → A → ℝ} (hpos : ∀ s a, 0 < π s a) (η : ℝ)
    (q : QTable S A) (s : S) (a : A) : 0 < mwStep η π q s a := by
  have := mwNorm_pos hpos η q s
  have := hpos s a
  unfold mwStep
  positivity

theorem mwStep_isPolicy [Nonempty A] {π : S → A → ℝ} (hpos : ∀ s a, 0 < π s a) (η : ℝ)
    (q : QTable S A) : IsPolicy (mwStep η π q) := by
  intro s
  refine ⟨fun a => (mwStep_pos hpos η q s a).le, ?_⟩
  simp only [mwStep, ← Finset.sum_div]
  exact div_self (mwNorm_pos hpos η q s).ne'

/-- **Adding a function of the state does not change the step.** -/
theorem mwStep_shift (η : ℝ) (π : S → A → ℝ) (q : QTable S A) (b : S → ℝ) :
    mwStep η π (fun i => q i - b i.1) = mwStep η π q := by
  funext s a
  have he (x : ℝ) : Real.exp (-η * (x - b s)) = Real.exp (-η * x) * Real.exp (η * b s) := by
    rw [← Real.exp_add]; ring_nf
  have hZ : mwNorm η π (fun i => q i - b i.1) s = mwNorm η π q s * Real.exp (η * b s) := by
    simp only [mwNorm, he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [mwStep, hZ, he]
  have := (Real.exp_pos (η * b s)).ne'
  field_simp

/-- The logarithmic form of the step. -/
theorem log_mwStep [Nonempty A] {π : S → A → ℝ} (hpos : ∀ s a, 0 < π s a) (η : ℝ)
    (q : QTable S A) (s : S) (a : A) :
    Real.log (mwStep η π q s a / π s a) = -η * q (s, a) - Real.log (mwNorm η π q s) := by
  have hZ := mwNorm_pos hpos η q s
  have hp := hpos s a
  have e : mwStep η π q s a / π s a = Real.exp (-η * q (s, a)) / mwNorm η π q s := by
    simp only [mwStep]
    field_simp
  rw [e, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- **Jensen's inequality for the normalizer**: `log Z(s) ≥ -η Σ_a π(s, a) q(s, a)`. -/
theorem log_mwNorm_ge {π : S → A → ℝ} (hπ : IsPolicy π) (η : ℝ) (q : QTable S A) (s : S) :
    -η * ∑ a, π s a * q (s, a) ≤ Real.log (mwNorm η π q s) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ a, π s a * q (s, a) := ⟨_, rfl⟩
  rw [← hm]
  have hge : Real.exp (-η * m) ≤ mwNorm η π q s := by
    have h1 : ∀ b, π s b * (Real.exp (-η * m) * (1 + -η * (q (s, b) - m))) ≤
        π s b * Real.exp (-η * q (s, b)) := by
      intro b
      apply mul_le_mul_of_nonneg_left _ ((hπ s).1 b)
      have h2 : Real.exp (-η * q (s, b)) = Real.exp (-η * m) * Real.exp (-η * (q (s, b) - m)) := by
        rw [← Real.exp_add]; ring_nf
      rw [h2]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _ |>.trans' (by linarith))
        (Real.exp_pos _).le
    have hs : ∑ b, π s b * (q (s, b) - m) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ s).2, one_mul, ← hm,
        sub_self]
    have hsplit : ∀ b, π s b * (Real.exp (-η * m) * (1 + -η * (q (s, b) - m))) =
        Real.exp (-η * m) * π s b + Real.exp (-η * m) * -η * (π s b * (q (s, b) - m)) :=
      fun b => by ring
    calc Real.exp (-η * m) = ∑ b, π s b * (Real.exp (-η * m) * (1 + -η * (q (s, b) - m))) := by
          rw [Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, hs, (hπ s).2]
          ring
      _ ≤ mwNorm η π q s := Finset.sum_le_sum fun b _ => h1 b
  have := Real.log_le_log (Real.exp_pos _) hge
  rwa [Real.log_exp] at this

/-- **The row of the next policy**: `Σ_a π'(s, a) q(s, a) ≤ -(1/η) log Z(s)`. -/
theorem mw_next_row [Nonempty A] {π : S → A → ℝ} (hπ : IsPolicy π) (hpos : ∀ s a, 0 < π s a)
    {η : ℝ} (hη : 0 < η) (q : QTable S A) (s : S) :
    ∑ a, mwStep η π q s a * q (s, a) ≤ -(Real.log (mwNorm η π q s) / η) := by
  have hkl := kl_nonneg ((mwStep_isPolicy hpos η q) s) (hπ s) (hpos s)
  have e : kl (mwStep η π q s) (π s) =
      -η * ∑ a, mwStep η π q s a * q (s, a) - Real.log (mwNorm η π q s) := by
    simp only [kl, log_mwStep hpos η q s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ((mwStep_isPolicy hpos η q) s).2, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [e] at hkl
  have h1 : (∑ a, mwStep η π q s a * q (s, a)) * η ≤ -Real.log (mwNorm η π q s) := by linarith
  calc ∑ a, mwStep η π q s a * q (s, a)
      = (∑ a, mwStep η π q s a * q (s, a)) * η / η := by field_simp
    _ ≤ -Real.log (mwNorm η π q s) / η := div_le_div_of_nonneg_right h1 hη.le
    _ = -(Real.log (mwNorm η π q s) / η) := by ring

/-- **The comparison row**: for a policy `π*`,
`Σ_a π*(s, a) q(s, a) = -(KL(π* ‖ π) - KL(π* ‖ π'))/η - log Z(s)/η`. -/
theorem mw_compare_row [Nonempty A] {π : S → A → ℝ} (hpos : ∀ s a, 0 < π s a) {η : ℝ}
    (hη : 0 < η) (q : QTable S A) {πs : S → A → ℝ} (hπs : IsPolicy πs) (s : S) :
    ∑ a, πs s a * q (s, a) =
      -(kl (πs s) (π s) - kl (πs s) (mwStep η π q s)) / η - Real.log (mwNorm η π q s) / η := by
  have hterm : ∀ a, πs s a * Real.log (πs s a / π s a) -
      πs s a * Real.log (πs s a / mwStep η π q s a) =
      πs s a * (-η * q (s, a) - Real.log (mwNorm η π q s)) := by
    intro a
    rw [← log_mwStep hpos η q s a]
    rcases ((hπs s).1 a).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := hpos s a
      have h2 := mwStep_pos hpos η q s a
      rw [Real.log_div h.ne' h1.ne', Real.log_div h.ne' h2.ne', Real.log_div h2.ne' h1.ne']
      ring
  have hsum : kl (πs s) (π s) - kl (πs s) (mwStep η π q s) =
      -η * ∑ a, πs s a * q (s, a) - Real.log (mwNorm η π q s) := by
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

/-- A row of a probability vector against a table error. -/
theorem row_error {p : A → ℝ} (hp : IsProbabilityRow p) {u v : A → ℝ} {ε : ℝ}
    (h : ∀ a, |u a - v a| ≤ ε) : |∑ a, p a * u a - ∑ a, p a * v a| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ a, (p a * u a - p a * v a)| ≤ ∑ a, |p a * u a - p a * v a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, p a * ε := Finset.sum_le_sum fun a _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp.1 a)]
        exact mul_le_mul_of_nonneg_left (h a) (hp.1 a)
    _ = ε := by rw [← Finset.sum_mul, hp.2, one_mul]

namespace MDP

variable [Fintype S] (M : MDP S A)

/-- **The natural policy gradient method with inexact advantages.** Let `πₜ₊₁ = mwStep η πₜ qₜ`
from a positive policy `π₀`, `η > 0`, where every table `qₜ` is within `ε` of the advantage of
`πₜ`, and let `π*` be optimal. For every probability row `ρ` and `T ≥ 1`, the average gap over
the first `T` policies is at most
`Σ_s D^{π*}_ρ(s) KL(π*(s) ‖ π₀(s)) / (η T) + 2 ‖c‖ / ((1 - γ)² T) + 2 ε / (1 - γ)²`. -/
theorem inexact_npg_rate [Nonempty A] {η ε : ℝ} (hη : 0 < η) {π : ℕ → S → A → ℝ}
    (h0 : IsPolicy (π 0)) (hpos0 : ∀ s a, 0 < π 0 s a) {q : ℕ → QTable S A}
    (hq : ∀ t i, |q t i - M.advantage (π t) i| ≤ ε)
    (hstep : ∀ t, π (t + 1) = mwStep η (π t) (q t))
    {ρ : StateValues S} (hρ : IsProbabilityRow ρ) {πs : S → A → ℝ} (hπs : IsPolicy πs)
    (hopt : M.polValue πs = M.optValue) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, (M.polCost (π t) ρ - M.optCost ρ)) / T ≤
      (∑ s, M.occupancy πs ρ s * kl (πs s) (π 0 s)) / (η * T) +
        2 * ‖M.cost‖ / ((1 - M.discount) ^ 2 * T) + 2 * ε / (1 - M.discount) ^ 2 := by
  have hγ := M.discount_lt_one
  have hγ0 := M.discount_nonneg
  have h1γ : 0 < 1 - M.discount := by linarith
  have hrun : ∀ t, IsPolicy (π t) ∧ ∀ s a, 0 < π t s a := by
    intro t
    induction t with
    | zero => exact ⟨h0, hpos0⟩
    | succ t ih =>
      rw [hstep t]
      exact ⟨mwStep_isPolicy ih.2 η (q t), mwStep_pos ih.2 η (q t)⟩
  set D := M.occupancy πs ρ with hD
  have hD0 : ∀ s, 0 ≤ D s := M.occupancy_nonneg hπs hρ
  have hmass : ∑ s, D s = 1 / (1 - M.discount) := M.occupancy_mass hπs hρ
  set ν : StateValues S := fun s => (1 - M.discount) * D s with hν
  have hνp : IsProbabilityRow ν := by
    refine ⟨fun s => mul_nonneg h1γ.le (hD0 s), ?_⟩
    rw [← Finset.mul_sum, hmass]
    field_simp
  set kl_t : ℕ → ℝ := fun t => ∑ s, D s * kl (πs s) (π t s) with hkl
  set Jν : ℕ → ℝ := fun t => M.polCost (π t) ν with hJν
  set LZ : ℕ → ℝ := fun t => ∑ s, D s * Real.log (mwNorm η (π t) (q t) s) with hLZ
  -- the comparison with the optimal policy
  have hI : ∀ t, M.polCost (π t) ρ - M.optCost ρ ≤
      (kl_t t - kl_t (t + 1)) / η + LZ t / η + ε / (1 - M.discount) := by
    intro t
    obtain ⟨hπt, hpt⟩ := hrun t
    have hpd := M.performance_difference hπs hρ (π := π t)
    have hcost : M.optCost ρ = M.polCost πs ρ := by simp only [optCost, polCost, hopt]
    have hrow : ∀ s, -(∑ a, πs s a * M.advantage (π t) (s, a)) ≤
        (kl (πs s) (π t s) - kl (πs s) (π (t + 1) s)) / η +
          Real.log (mwNorm η (π t) (q t) s) / η + ε := by
      intro s
      have hc := mw_compare_row hpt hη (q t) hπs s
      rw [← hstep t] at hc
      have he := row_error (hπs s) (u := fun a => q t (s, a))
        (v := fun a => M.advantage (π t) (s, a)) (fun a => hq t (s, a))
      have h1 := (abs_le.mp he).2
      have e : -(∑ a, πs s a * q t (s, a)) = (kl (πs s) (π t s) - kl (πs s) (π (t + 1) s)) / η +
          Real.log (mwNorm η (π t) (q t) s) / η := by rw [hc]; ring
      linarith
    have e1 : M.polCost (π t) ρ - M.optCost ρ =
        ∑ s, D s * -(∑ a, πs s a * M.advantage (π t) (s, a)) := by
      rw [hcost]
      have : M.polCost (π t) ρ - M.polCost πs ρ = -(M.polCost πs ρ - M.polCost (π t) ρ) := by
        ring
      rw [this, hpd, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have e2 : ∑ s, D s * ((kl (πs s) (π t s) - kl (πs s) (π (t + 1) s)) / η +
        Real.log (mwNorm η (π t) (q t) s) / η + ε) =
        (kl_t t - kl_t (t + 1)) / η + LZ t / η + ε / (1 - M.discount) := by
      have hs : ∀ s, D s * ((kl (πs s) (π t s) - kl (πs s) (π (t + 1) s)) / η +
          Real.log (mwNorm η (π t) (q t) s) / η + ε) =
          (D s * kl (πs s) (π t s) - D s * kl (πs s) (π (t + 1) s)) / η +
            D s * Real.log (mwNorm η (π t) (q t) s) / η + ε * D s := fun s => by ring
      rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
      simp only [hkl, hLZ]
      ring
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hrow s) (hD0 s)
  -- the step, measured from the weighted start distribution
  have hII : ∀ t, LZ t / η ≤ (Jν t - Jν (t + 1)) / (1 - M.discount) +
      (2 * ε / (1 - M.discount) - ε) / (1 - M.discount) := by
    intro t
    obtain ⟨hπt, hpt⟩ := hrun t
    have hπ' := (hrun (t + 1)).1
    have hpd := M.performance_difference hπ' hνp (π := π t)
    set g : S → ℝ := fun s => -(Real.log (mwNorm η (π t) (q t) s) / η) + ε with hg
    have hgrow : ∀ s, ∑ a, π (t + 1) s a * M.advantage (π t) (s, a) ≤ g s := by
      intro s
      have h1 := mw_next_row hπt hpt hη (q t) s
      rw [← hstep t] at h1
      have he := row_error (hπ' s) (u := fun a => M.advantage (π t) (s, a))
        (v := fun a => q t (s, a)) (fun a => by rw [abs_sub_comm]; exact hq t (s, a))
      have h2 := (abs_le.mp he).2
      simp only [hg]
      linarith
    have hg2 : ∀ s, g s ≤ 2 * ε := by
      intro s
      have hj := log_mwNorm_ge hπt η (q t) s
      have hsa := M.sum_advantage hπt s
      have he := row_error (hπt s) (u := fun a => q t (s, a))
        (v := fun a => M.advantage (π t) (s, a)) (fun a => hq t (s, a))
      have h2 := (abs_le.mp he).2
      have h3 : -η * ε ≤ Real.log (mwNorm η (π t) (q t) s) := by
        have : ∑ a, π t s a * q t (s, a) ≤ ε := by linarith
        nlinarith
      have h4 : -(Real.log (mwNorm η (π t) (q t) s) / η) ≤ ε := by
        rw [neg_le, le_div_iff₀ hη]
        linarith
      simp only [hg]
      linarith
    have hle := M.le_occupancy hπ' hνp
    have hocc0 := M.occupancy_nonneg hπ' hνp
    have hmass' := M.occupancy_mass hπ' hνp
    have hstep' : Jν (t + 1) - Jν t ≤
        ∑ s, ν s * g s - 2 * ε + 2 * ε / (1 - M.discount) := by
      simp only [hJν]
      rw [hpd]
      calc ∑ s, M.occupancy (π (t + 1)) ν s * ∑ a, π (t + 1) s a * M.advantage (π t) (s, a)
          ≤ ∑ s, M.occupancy (π (t + 1)) ν s * g s :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hgrow s) (hocc0 s)
        _ = ∑ s, (M.occupancy (π (t + 1)) ν s * (g s - 2 * ε) +
              2 * ε * M.occupancy (π (t + 1)) ν s) :=
            Finset.sum_congr rfl fun s _ => by ring
        _ ≤ ∑ s, (ν s * (g s - 2 * ε) + 2 * ε * M.occupancy (π (t + 1)) ν s) :=
            Finset.sum_le_sum fun s _ => by
              have h1 := hle s
              have h2 := hg2 s
              nlinarith
        _ = ∑ s, ν s * g s - 2 * ε + 2 * ε / (1 - M.discount) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass']
            have : ∑ s, ν s * (g s - 2 * ε) = ∑ s, ν s * g s - 2 * ε * ∑ s, ν s := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun s _ => by ring
            rw [this, hνp.2]
            ring
    have hνg : ∑ s, ν s * g s = -((1 - M.discount) * LZ t / η) + ε := by
      have : ∑ s, ν s * g s = ∑ s, (-((1 - M.discount) * (D s * Real.log
          (mwNorm η (π t) (q t) s)) / η) + ε * ν s) :=
        Finset.sum_congr rfl fun s _ => by simp only [hg, hν]; ring
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hνp.2, Finset.sum_neg_distrib,
        ← Finset.sum_div, ← Finset.mul_sum]
      simp only [hLZ]
      ring
    rw [hνg] at hstep'
    rw [div_le_iff₀ hη]
    have hfin : (1 - M.discount) * LZ t / η ≤ Jν t - Jν (t + 1) - ε + 2 * ε / (1 - M.discount) := by
      linarith
    have e : ((Jν t - Jν (t + 1)) / (1 - M.discount) +
        (2 * ε / (1 - M.discount) - ε) / (1 - M.discount)) * η =
        (Jν t - Jν (t + 1) - ε + 2 * ε / (1 - M.discount)) * η / (1 - M.discount) := by
      field_simp
      ring
    rw [e, le_div_iff₀ h1γ]
    have h5 := mul_le_mul_of_nonneg_right hfin hη.le
    have e2 : (1 - M.discount) * LZ t / η * η = LZ t * (1 - M.discount) := by
      field_simp
    linarith
  -- one step
  have hone : ∀ t, M.polCost (π t) ρ - M.optCost ρ ≤ (kl_t t - kl_t (t + 1)) / η +
      (Jν t - Jν (t + 1)) / (1 - M.discount) + 2 * ε / (1 - M.discount) ^ 2 := by
    intro t
    have h1 := hI t
    have h2 := hII t
    have e : ε / (1 - M.discount) + (2 * ε / (1 - M.discount) - ε) / (1 - M.discount) =
        2 * ε / (1 - M.discount) ^ 2 := by
      field_simp
      ring
    linarith
  -- summing
  have hsum : ∀ n, ∑ t ∈ Finset.range n, (M.polCost (π t) ρ - M.optCost ρ) ≤
      (kl_t 0 - kl_t n) / η + (Jν 0 - Jν n) / (1 - M.discount) +
        n * (2 * ε / (1 - M.discount) ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hone n
      have e1 : (kl_t 0 - kl_t (n + 1)) / η =
          (kl_t 0 - kl_t n) / η + (kl_t n - kl_t (n + 1)) / η := by ring
      have e2 : (Jν 0 - Jν (n + 1)) / (1 - M.discount) =
          (Jν 0 - Jν n) / (1 - M.discount) + (Jν n - Jν (n + 1)) / (1 - M.discount) := by ring
      rw [e1, e2]
      push_cast
      linarith
  have hS := hsum T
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
  have h1 : (kl_t 0 - kl_t T) / η ≤ kl_t 0 / η := by
    rw [div_le_div_iff_of_pos_right hη]; linarith
  have h2 : (Jν 0 - Jν T) / (1 - M.discount) ≤ 2 * ‖M.cost‖ / (1 - M.discount) ^ 2 := by
    rw [div_le_iff₀ h1γ]
    have e : 2 * ‖M.cost‖ / (1 - M.discount) ^ 2 * (1 - M.discount) =
        2 * ‖M.cost‖ / (1 - M.discount) := by
      field_simp
    rw [e]
    exact hJbound
  have e : (∑ s, M.occupancy πs ρ s * kl (πs s) (π 0 s)) / (η * T) +
      2 * ‖M.cost‖ / ((1 - M.discount) ^ 2 * T) + 2 * ε / (1 - M.discount) ^ 2 =
      (kl_t 0 / η + 2 * ‖M.cost‖ / (1 - M.discount) ^ 2 +
        T * (2 * ε / (1 - M.discount) ^ 2)) / T := by
    simp only [hkl, hD]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hT'.le

/-- **Inexact action values from the uniform policy.** Let `π₀` be uniform and
`πₜ₊₁ = mwStep η πₜ Q̂ₜ`, `η > 0`, where every table `Q̂ₜ` is within `ε` of the action values of
`πₜ`, and let `π*` be optimal. For every probability row `ρ` and `T ≥ 1`, the average gap over
the first `T` policies is at most
`log |A| / (η (1 - γ) T) + 2 ‖c‖ / ((1 - γ)² T) + 2 ε / (1 - γ)²`. -/
theorem inexact_npg_q_uniform [Nonempty A] {η ε : ℝ} (hη : 0 < η) {π : ℕ → S → A → ℝ}
    (h0 : π 0 = fun _ _ => 1 / (Fintype.card A : ℝ)) {Q : ℕ → QTable S A}
    (hQ : ∀ t i, |Q t i - M.polQ (π t) i| ≤ ε)
    (hstep : ∀ t, π (t + 1) = mwStep η (π t) (Q t))
    {ρ : StateValues S} (hρ : IsProbabilityRow ρ) {πs : S → A → ℝ} (hπs : IsPolicy πs)
    (hopt : M.polValue πs = M.optValue) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, (M.polCost (π t) ρ - M.optCost ρ)) / T ≤
      Real.log (Fintype.card A) / (η * (1 - M.discount) * T) +
        2 * ‖M.cost‖ / ((1 - M.discount) ^ 2 * T) + 2 * ε / (1 - M.discount) ^ 2 := by
  have hγ := M.discount_lt_one
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hu : IsPolicy (π 0) := by
    rw [h0]
    intro s
    refine ⟨fun a => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hpos : ∀ s a, 0 < π 0 s a := by rw [h0]; intro s a; positivity
  have hq : ∀ t i, |(fun t (i : S × A) => Q t i - M.polValue (π t) i.1) t i -
      M.advantage (π t) i| ≤ ε := fun t i => by
    have e : Q t i - M.polValue (π t) i.1 - M.advantage (π t) i = Q t i - M.polQ (π t) i := by
      simp only [advantage]; ring
    simpa only [e] using hQ t i
  have hstep' : ∀ t, π (t + 1) =
      mwStep η (π t) ((fun t (i : S × A) => Q t i - M.polValue (π t) i.1) t) := fun t => by
    rw [hstep t]
    exact (mwStep_shift η (π t) (Q t) (M.polValue (π t))).symm
  have h := M.inexact_npg_rate hη hu hpos hq hstep' hρ hπs hopt hT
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
