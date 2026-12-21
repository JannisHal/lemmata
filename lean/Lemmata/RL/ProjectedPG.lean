module

public import Lemmata.RL.PolicyConvergence

@[expose] public section

/-!
# Projected policy gradient descent

Each step moves against the policy gradient and projects back onto the policies in the
Euclidean norm. With the step `1/L` for an upper bound `L` of the smoothness constant
`2 γ |A| ‖c‖/(1 - γ)³` the cost decreases by `(L/2) ‖πₜ₊₁ - πₜ‖²`, a short step bounds the
Frank–Wolfe gap, and gradient domination turns this into the rate `O(1/√T)` for the gap to the
optimum.
-/

namespace Lemmata.RL

open Function Filter
open scoped Topology BigOperators

noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A]

omit [Fintype S] in
theorem isPolicy_segment {p u : S → A → ℝ} (hp : IsPolicy p) (hu : IsPolicy u) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : IsPolicy fun s a => p s a + ε * (u s a - p s a) := by
  intro s
  refine ⟨fun a => ?_, ?_⟩
  · have h1 := (hp s).1 a
    have h2 := (hu s).1 a
    nlinarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, (hp s).2, (hu s).2]
    ring

/-- **The variational inequality of a projection onto the policies**: if `p` is a policy at
least as close to `z` as every policy, then `Σ_{s,a} (z - p)(u - p) ≤ 0` for every policy `u`. -/
theorem projection_vi {z p : S → A → ℝ} (hp : IsPolicy p)
    (hmin : ∀ u, IsPolicy u → ∑ s, ∑ a, (z s a - p s a) ^ 2 ≤ ∑ s, ∑ a, (z s a - u s a) ^ 2)
    {u : S → A → ℝ} (hu : IsPolicy u) :
    ∑ s, ∑ a, (z s a - p s a) * (u s a - p s a) ≤ 0 := by
  set v := ∑ s, ∑ a, (z s a - p s a) * (u s a - p s a) with hv
  set W := ∑ s, ∑ a, (u s a - p s a) ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have key : ∀ ε, 0 < ε → ε ≤ 1 → 2 * v ≤ ε * W := by
    intro ε hε hε1
    have h := hmin _ (isPolicy_segment hp hu hε.le hε1)
    have e : ∑ s, ∑ a, (z s a - (p s a + ε * (u s a - p s a))) ^ 2 =
        ∑ s, ∑ a, (z s a - p s a) ^ 2 - 2 * ε * v + ε ^ 2 * W := by
      simp only [hv, hW, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e] at h
    have h2 : 2 * ε * v ≤ ε ^ 2 * W := by linarith
    have h3 : ε * (2 * v) ≤ ε * (ε * W) := by nlinarith
    exact le_of_mul_le_mul_left h3 hε
  by_contra hpos
  rw [not_le] at hpos
  set ε := min 1 (v / (W + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hpos (by linarith))
  have h := key ε hε0 (min_le_left _ _)
  have h1 : ε * W ≤ v / (W + 1) * W := mul_le_mul_of_nonneg_right (min_le_right _ _) hW0
  have h2 : v / (W + 1) * W < v := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Cauchy–Schwarz for tables.** -/
theorem table_cauchy_schwarz (x y : S → A → ℝ) :
    (∑ s, ∑ a, x s a * y s a) ^ 2 ≤ (∑ s, ∑ a, x s a ^ 2) * ∑ s, ∑ a, y s a ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S × A))
    (fun i => x i.1 i.2) (fun i => y i.1 i.2)
  simpa only [← Finset.univ_product_univ, Finset.sum_product] using h

theorem table_inner_le (x y : S → A → ℝ) :
    ∑ s, ∑ a, x s a * y s a ≤ √(∑ s, ∑ a, x s a ^ 2) * √(∑ s, ∑ a, y s a ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (table_cauchy_schwarz x y)

/-- Two policies are at squared Euclidean distance at most `2 |S|`. -/
theorem policy_sqdist_le {u v : S → A → ℝ} (hu : IsPolicy u) (hv : IsPolicy v) :
    ∑ s, ∑ a, (u s a - v s a) ^ 2 ≤ 2 * Fintype.card S := by
  have hrow : ∀ s, ∑ a, (u s a - v s a) ^ 2 ≤ 2 := by
    intro s
    have hu1 : ∀ a, u s a ≤ 1 := fun a => by
      rw [← (hu s).2]; exact Finset.single_le_sum (fun b _ => (hu s).1 b) (Finset.mem_univ a)
    have hv1 : ∀ a, v s a ≤ 1 := fun a => by
      rw [← (hv s).2]; exact Finset.single_le_sum (fun b _ => (hv s).1 b) (Finset.mem_univ a)
    calc ∑ a, (u s a - v s a) ^ 2 ≤ ∑ a, (u s a + v s a) := Finset.sum_le_sum fun a _ => by
          have := (hu s).1 a
          have := (hv s).1 a
          nlinarith [hu1 a, hv1 a]
      _ = 2 := by rw [Finset.sum_add_distrib, (hu s).2, (hv s).2]; norm_num
  calc ∑ s, ∑ a, (u s a - v s a) ^ 2 ≤ ∑ _s : S, (2 : ℝ) := Finset.sum_le_sum fun s _ => hrow s
    _ = 2 * Fintype.card S := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

namespace MDP

variable (M : MDP S A)

/-- **The norm of the policy gradient**: `‖∇J_μ(π)‖² ≤ |A| ‖c‖²/(1 - γ)⁴`. -/
theorem polGrad_sq_le {π : S → A → ℝ} (hπ : IsPolicy π) {μ : StateValues S}
    (hμ : IsProbabilityRow μ) :
    ∑ s, ∑ a, M.polGrad π μ s a ^ 2 ≤ Fintype.card A * ‖M.cost‖ ^ 2 / (1 - M.discount) ^ 4 := by
  have hγ := M.discount_lt_one
  set C := ‖M.cost‖ / (1 - M.discount) with hC
  have hQ : ∀ s a, M.polQ π (s, a) ^ 2 ≤ C ^ 2 := by
    intro s a
    have h := (show |M.polQ π (s, a)| ≤ ‖M.polQ π‖ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (M.polQ π) (s, a)).trans (M.polQ_norm_le hπ)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hD := M.occupancy_nonneg hπ hμ
  have hmass := M.occupancy_mass hπ hμ
  calc ∑ s, ∑ a, M.polGrad π μ s a ^ 2
      ≤ ∑ s, M.occupancy π μ s ^ 2 * (Fintype.card A * C ^ 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        calc ∑ a, M.polGrad π μ s a ^ 2 ≤ ∑ _a : A, M.occupancy π μ s ^ 2 * C ^ 2 :=
              Finset.sum_le_sum fun a _ => by
                simp only [polGrad, mul_pow]
                exact mul_le_mul_of_nonneg_left (hQ s a) (sq_nonneg _)
          _ = M.occupancy π μ s ^ 2 * (Fintype.card A * C ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ = (∑ s, M.occupancy π μ s ^ 2) * (Fintype.card A * C ^ 2) := by rw [Finset.sum_mul]
    _ ≤ (∑ s, M.occupancy π μ s) ^ 2 * (Fintype.card A * C ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun s _ => hD s
    _ = Fintype.card A * ‖M.cost‖ ^ 2 / (1 - M.discount) ^ 4 := by
        rw [hmass, hC]
        field_simp

/-- A **projected policy gradient run** with step `η` from the start distribution `μ`: every
`πₜ₊₁` is a policy that is a Euclidean projection of `πₜ - η ∇J_μ(πₜ)` onto the policies. -/
def IsProjectedPGRun (μ : StateValues S) (η : ℝ) (π : ℕ → S → A → ℝ) : Prop :=
  (∀ t, IsPolicy (π t)) ∧ ∀ t u, IsPolicy u →
    ∑ s, ∑ a, (π t s a - η * M.polGrad (π t) μ s a - π (t + 1) s a) ^ 2 ≤
      ∑ s, ∑ a, (π t s a - η * M.polGrad (π t) μ s a - u s a) ^ 2

/-- **The rate of projected policy gradient descent.** Let `μ` and `ρ` be probability rows, let
`π*` be an optimal policy whose occupancy measure from `ρ` is at most `κ μ`, and let
`L ≥ 2 γ |A| ‖c‖/(1 - γ)³`, `L > 0`. For a projected policy gradient run with step `1/L` from `μ`
and `T ≥ 1` there is `t < T` with
`J_ρ(πₜ) - J*_ρ ≤ κ (√|A| ‖c‖/(1 - γ)² + L √(2 |S|)) √(2 (J_μ(π₀) - J*_μ)/(L T))`. -/
theorem projected_pg_rate [Nonempty A] {μ ρ : StateValues S} (hμ : IsProbabilityRow μ)
    (hρ : IsProbabilityRow ρ) {πs : S → A → ℝ} (hπs : IsPolicy πs)
    (hopt : M.polValue πs = M.optValue) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ s, M.occupancy πs ρ s ≤ κ * μ s) {L : ℝ} (hL0 : 0 < L)
    (hL : 2 * M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3 ≤ L)
    {π : ℕ → S → A → ℝ} (hrun : M.IsProjectedPGRun μ (1 / L) π) {T : ℕ} (hT : 0 < T) :
    ∃ t < T, M.polCost (π t) ρ - M.optCost ρ ≤
      κ * (√(Fintype.card A) * ‖M.cost‖ / (1 - M.discount) ^ 2 +
          L * √(2 * Fintype.card S)) *
        √(2 * (M.polCost (π 0) μ - M.optCost μ) / (L * T)) := by
  have hγ := M.discount_lt_one
  have hγ0 := M.discount_nonneg
  obtain ⟨hpol, hproj⟩ := hrun
  set G : ℕ → S → A → ℝ := fun t => M.polGrad (π t) μ with hG
  set d : ℕ → ℝ := fun t => ∑ s, ∑ a, (π t s a - π (t + 1) s a) ^ 2 with hd
  have hd0 : ∀ t, 0 ≤ d t := fun t =>
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  -- the variational inequality of each step
  have hvi : ∀ t u, IsPolicy u → ∑ s, ∑ a, (π t s a - π (t + 1) s a) * (u s a - π (t + 1) s a) ≤
      (1 / L) * ∑ s, ∑ a, G t s a * (u s a - π (t + 1) s a) := by
    intro t u hu
    have h := projection_vi (z := fun s a => π t s a - (1 / L) * G t s a) (hpol (t + 1))
      (fun u hu => hproj t u hu) hu
    have e : ∑ s, ∑ a, (π t s a - 1 / L * G t s a - π (t + 1) s a) * (u s a - π (t + 1) s a) =
        ∑ s, ∑ a, (π t s a - π (t + 1) s a) * (u s a - π (t + 1) s a) -
          1 / L * ∑ s, ∑ a, G t s a * (u s a - π (t + 1) s a) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e] at h
    linarith
  -- sufficient decrease
  have hdesc : ∀ t, M.polCost (π (t + 1)) μ ≤ M.polCost (π t) μ - L / 2 * d t := by
    intro t
    have hsm := M.smooth_sq (hpol t) (hpol (t + 1)) hμ
    have h1 := hvi t (π t) (hpol t)
    have e1 : ∑ s, ∑ a, (π t s a - π (t + 1) s a) * (π t s a - π (t + 1) s a) = d t := by
      simp only [hd, sq]
    have e2 : ∑ s, ∑ a, G t s a * (π t s a - π (t + 1) s a) =
        -∑ s, ∑ a, M.polGrad (π t) μ s a * (π (t + 1) s a - π t s a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hG]
      ring
    rw [e1, e2] at h1
    have hsq : M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3 *
        (∑ s, ∑ a, (π (t + 1) s a - π t s a) ^ 2) ≤ L / 2 * d t := by
      have e3 : ∑ s, ∑ a, (π (t + 1) s a - π t s a) ^ 2 = d t := by
        simp only [hd]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [e3]
      have : M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3 ≤ L / 2 := by
        have e4 : 2 * M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3 =
            2 * (M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3) := by ring
        linarith
      exact mul_le_mul_of_nonneg_right this (hd0 t)
    rw [abs_le] at hsm
    have hL1 : 1 / L * L = 1 := by field_simp
    nlinarith [hsm.2]
  -- summing the decrease
  have hopt0 : M.optCost μ ≤ M.polCost (π T) μ := M.optCost_le (hpol T) hμ.1
  have hsumd : ∀ n, L / 2 * ∑ t ∈ Finset.range n, d t ≤ M.polCost (π 0) μ - M.polCost (π n) μ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hdesc n]
  set Δ := M.polCost (π 0) μ - M.optCost μ with hΔ
  have hΔsum : L / 2 * ∑ t ∈ Finset.range T, d t ≤ Δ := by
    have := hsumd T
    linarith
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨t, ht, hdt⟩ : ∃ t < T, d t ≤ 2 * Δ / (L * T) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ t ∈ Finset.range T, 2 * Δ / (L * T) < ∑ t ∈ Finset.range T, d t :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hT⟩ fun t ht =>
        hcon t (Finset.mem_range.mp ht)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have e : (T : ℝ) * (2 * Δ / (L * T)) = 2 * Δ / L := by field_simp
    rw [e] at hlt
    have : Δ < L / 2 * ∑ t ∈ Finset.range T, d t := by
      rw [div_lt_iff₀ hL0] at hlt
      nlinarith
    linarith
  refine ⟨t, ht, ?_⟩
  -- the Frank–Wolfe gap at `πₜ`
  obtain ⟨σ, hσ⟩ := exists_greedy (M.polQ (π t))
  have hgap := M.fw_gap_greedy (hpol t) hσ μ
  have hdom := M.gradient_domination (hpol t) hπs hopt hμ hρ hκ0 hκ
  rw [← hgap] at hdom
  set u := detPolicy σ with hu
  have hu' : IsPolicy u := detPolicy_isPolicy σ
  have hsplit : ∑ s, ∑ a, M.polGrad (π t) μ s a * (π t s a - u s a) =
      ∑ s, ∑ a, G t s a * (π t s a - π (t + 1) s a) +
        ∑ s, ∑ a, G t s a * (π (t + 1) s a - u s a) := by
    simp only [hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  set Gb := √(Fintype.card A) * ‖M.cost‖ / (1 - M.discount) ^ 2 with hGb
  have hGnorm : √(∑ s, ∑ a, G t s a ^ 2) ≤ Gb := by
    rw [hGb]
    have h := M.polGrad_sq_le (hpol t) hμ
    have e : Fintype.card A * ‖M.cost‖ ^ 2 / (1 - M.discount) ^ 4 =
        (√(Fintype.card A) * ‖M.cost‖ / (1 - M.discount) ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
    rw [e] at h
    exact Real.sqrt_le_sqrt h |>.trans_eq (Real.sqrt_sq (by positivity))
  have hpart1 : ∑ s, ∑ a, G t s a * (π t s a - π (t + 1) s a) ≤ Gb * √(d t) := by
    have := table_inner_le (G t) (fun s a => π t s a - π (t + 1) s a)
    exact this.trans (mul_le_mul_of_nonneg_right hGnorm (Real.sqrt_nonneg _))
  have hpart2 : ∑ s, ∑ a, G t s a * (π (t + 1) s a - u s a) ≤
      L * (√(d t) * √(2 * Fintype.card S)) := by
    have h := hvi t u hu'
    have e : ∑ s, ∑ a, G t s a * (π (t + 1) s a - u s a) =
        -∑ s, ∑ a, G t s a * (u s a - π (t + 1) s a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hcs : ∑ s, ∑ a, (π t s a - π (t + 1) s a) * (π (t + 1) s a - u s a) ≤
        √(d t) * √(2 * Fintype.card S) := by
      refine (table_inner_le _ _).trans (mul_le_mul le_rfl ?_ (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
      exact Real.sqrt_le_sqrt (policy_sqdist_le (hpol (t + 1)) hu')
    have e2 : ∑ s, ∑ a, (π t s a - π (t + 1) s a) * (u s a - π (t + 1) s a) =
        -∑ s, ∑ a, (π t s a - π (t + 1) s a) * (π (t + 1) s a - u s a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e2] at h
    rw [e]
    have hL1 : L * (1 / L) = 1 := by field_simp
    have h3 : L * -(∑ s, ∑ a, (π t s a - π (t + 1) s a) * (π (t + 1) s a - u s a)) ≤
        ∑ s, ∑ a, G t s a * (u s a - π (t + 1) s a) := by
      have := mul_le_mul_of_nonneg_left h hL0.le
      rwa [← mul_assoc, hL1, one_mul] at this
    have h4 := mul_le_mul_of_nonneg_left hcs hL0.le
    linarith
  have hfw : ∑ s, ∑ a, M.polGrad (π t) μ s a * (π t s a - u s a) ≤
      (Gb + L * √(2 * Fintype.card S)) * √(d t) := by
    rw [hsplit]
    nlinarith
  have hsq : √(d t) ≤ √(2 * Δ / (L * T)) := Real.sqrt_le_sqrt hdt
  calc M.polCost (π t) ρ - M.optCost ρ
      ≤ κ * ∑ s, ∑ a, M.polGrad (π t) μ s a * (π t s a - u s a) := hdom
    _ ≤ κ * ((Gb + L * √(2 * Fintype.card S)) * √(d t)) := mul_le_mul_of_nonneg_left hfw hκ0
    _ ≤ κ * ((Gb + L * √(2 * Fintype.card S)) * √(2 * Δ / (L * T))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq ?_) hκ0
        have : 0 ≤ Gb := by rw [hGb]; positivity
        positivity
    _ = κ * (Gb + L * √(2 * Fintype.card S)) * √(2 * Δ / (L * T)) := by ring

end MDP

end

end Lemmata.RL
