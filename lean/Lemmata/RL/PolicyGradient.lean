module

public import Lemmata.RL.Policy
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# The policy gradient theorem

In the direct parametrization, where the policy itself is the parameter, the expected
discounted cost has the gradient `D^π_μ(s) Q^π(s, a)`: the first-order remainder is a product of
the change of the occupancy measure and the change of the policy, and the occupancy measure
changes by at most `γ/(1 - γ)²` times the change of the policy. This gives an explicit
smoothness constant, and the gradient for every differentiable parametrization by the chain
rule.
-/

namespace Lemmata.RL

open Function Filter Asymptotics
open scoped Topology BigOperators

noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A]

namespace MDP

variable (M : MDP S A)

/-- The **policy gradient** in the direct parametrization: `D^π_μ(s) Q^π(s, a)`. -/
def polGrad (π : S → A → ℝ) (μ : StateValues S) (s : S) (a : A) : ℝ :=
  M.occupancy π μ s * M.polQ π (s, a)

theorem sum_sub_mul_polQ {π π' : S → A → ℝ} (hπ : IsPolicy π) (hπ' : IsPolicy π') (s : S) :
    ∑ a, π' s a * M.advantage π (s, a) = ∑ a, (π' s a - π s a) * M.polQ π (s, a) := by
  simp only [advantage, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ' s).2,
    one_mul, ← M.polValue_eq_sum hπ]

/-- **The first-order identity**: the remainder of the first-order expansion of the expected
cost is `Σ_s (D^{π'}(s) - D^π(s)) Σ_a (π' - π)(s, a) Q^π(s, a)`. -/
theorem first_order {π π' : S → A → ℝ} (hπ : IsPolicy π) (hπ' : IsPolicy π')
    {μ : StateValues S} (hμ : IsProbabilityRow μ) :
    M.polCost π' μ - M.polCost π μ - ∑ s, ∑ a, M.polGrad π μ s a * (π' s a - π s a) =
      ∑ s, (M.occupancy π' μ s - M.occupancy π μ s) *
        ∑ a, (π' s a - π s a) * M.polQ π (s, a) := by
  rw [M.performance_difference hπ' hμ]
  simp only [M.sum_sub_mul_polQ hπ hπ', polGrad]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The occupancy measure is Lipschitz in the policy**: if `Σ_a |π'(s, a) - π(s, a)| ≤ δ` at
every state, then `Σ_s |D^{π'}(s) - D^π(s)| ≤ γ δ/(1 - γ)²`. -/
theorem occupancy_lipschitz {π π' : S → A → ℝ} (hπ : IsPolicy π) (hπ' : IsPolicy π')
    {μ : StateValues S} (hμ : IsProbabilityRow μ) {δ : ℝ}
    (hδ : ∀ s, ∑ a, |π' s a - π s a| ≤ δ) :
    ∑ s, |M.occupancy π' μ s - M.occupancy π μ s| ≤
      M.discount / (1 - M.discount) ^ 2 * δ := by
  have hγ := M.discount_lt_one
  have h0 := M.discount_nonneg
  set y : S → ℝ := fun s => M.occupancy π' μ s - M.occupancy π μ s with hy
  -- the row differences
  have hrow : ∀ s, ∑ s', |M.polRow π' s s' - M.polRow π s s'| ≤ δ := by
    intro s
    calc ∑ s', |M.polRow π' s s' - M.polRow π s s'|
        = ∑ s', |∑ a, (π' s a - π s a) * M.nominal (s, a) s'| := by
          simp only [polRow, ← Finset.sum_sub_distrib, sub_mul]
      _ ≤ ∑ s', ∑ a, |π' s a - π s a| * M.nominal (s, a) s' := by
          refine Finset.sum_le_sum fun s' _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg ((M.nominal_prob (s, a)).1 s')]
      _ = ∑ a, |π' s a - π s a| := by
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, (M.nominal_prob _).2, mul_one]
      _ ≤ δ := hδ s
  -- the equation for the difference
  have hyeq : ∀ s', y s' = M.discount * ∑ s, y s * M.polRow π' s s' +
      M.discount * ∑ s, M.occupancy π μ s * (M.polRow π' s s' - M.polRow π s s') := by
    intro s'
    simp only [hy]
    rw [M.occupancy_fixed hπ' hμ s', M.occupancy_fixed hπ hμ s']
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hmass := M.occupancy_mass hπ hμ
  have hbound : ∑ s', |y s'| ≤ M.discount * ∑ s, |y s| + M.discount * (δ / (1 - M.discount)) := by
    calc ∑ s', |y s'|
        ≤ ∑ s', (M.discount * ∑ s, |y s| * M.polRow π' s s' +
            M.discount * ∑ s, M.occupancy π μ s * |M.polRow π' s s' - M.polRow π s s'|) := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [hyeq s']
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg h0]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) h0
            refine Finset.sum_le_sum fun s _ => ?_
            rw [abs_mul, abs_of_nonneg ((M.polRow_prob hπ' s).1 s')]
          · rw [abs_mul, abs_of_nonneg h0]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) h0
            refine Finset.sum_le_sum fun s _ => ?_
            rw [abs_mul, abs_of_nonneg (M.occupancy_nonneg hπ hμ s)]
      _ = M.discount * ∑ s, |y s| +
            M.discount * ∑ s, M.occupancy π μ s * ∑ s', |M.polRow π' s s' - M.polRow π s s'| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          congr 2
          · refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.mul_sum, (M.polRow_prob hπ' s).2, mul_one]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
      _ ≤ M.discount * ∑ s, |y s| + M.discount * (δ / (1 - M.discount)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h0)
          calc ∑ s, M.occupancy π μ s * ∑ s', |M.polRow π' s s' - M.polRow π s s'|
              ≤ ∑ s, M.occupancy π μ s * δ :=
                Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hrow s)
                  (M.occupancy_nonneg hπ hμ s)
            _ = δ / (1 - M.discount) := by rw [← Finset.sum_mul, hmass]; ring
  have h1 : (1 - M.discount) * ∑ s', |y s'| ≤ M.discount * (δ / (1 - M.discount)) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - M.discount)
  have e : (1 - M.discount) * (M.discount * (δ / (1 - M.discount))) = M.discount * δ := by
    field_simp
  nlinarith

/-- **Smoothness of the expected cost in the policy**: if `Σ_a |π'(s, a) - π(s, a)| ≤ δ` at
every state, the first-order remainder is at most `γ ‖c‖ δ²/(1 - γ)³`. -/
theorem smooth {π π' : S → A → ℝ} (hπ : IsPolicy π) (hπ' : IsPolicy π')
    {μ : StateValues S} (hμ : IsProbabilityRow μ) {δ : ℝ}
    (hδ : ∀ s, ∑ a, |π' s a - π s a| ≤ δ) :
    |M.polCost π' μ - M.polCost π μ - ∑ s, ∑ a, M.polGrad π μ s a * (π' s a - π s a)| ≤
      M.discount * ‖M.cost‖ / (1 - M.discount) ^ 3 * δ ^ 2 := by
  have hγ := M.discount_lt_one
  have h0 := M.discount_nonneg
  have hQ := M.polQ_norm_le hπ
  set C := ‖M.cost‖ / (1 - M.discount) with hC
  have hC0 : 0 ≤ C := div_nonneg (norm_nonneg _) (by linarith)
  have hrow : ∀ s, |∑ a, (π' s a - π s a) * M.polQ π (s, a)| ≤ δ * C := by
    intro s
    calc |∑ a, (π' s a - π s a) * M.polQ π (s, a)|
        ≤ ∑ a, |π' s a - π s a| * C := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (show |M.polQ π (s, a)| ≤ ‖M.polQ π‖ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (M.polQ π) (s, a)).trans hQ
      _ = (∑ a, |π' s a - π s a|) * C := by rw [Finset.sum_mul]
      _ ≤ δ * C := mul_le_mul_of_nonneg_right (hδ s) hC0
  have hocc := M.occupancy_lipschitz hπ hπ' hμ hδ
  rw [M.first_order hπ hπ' hμ]
  rcases isEmpty_or_nonempty S with hS | hS
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
    have : 0 < 1 - M.discount := by linarith
    positivity
  have hδ0 : 0 ≤ δ :=
    (Finset.sum_nonneg fun a _ => abs_nonneg _).trans (hδ (Classical.arbitrary S))
  calc |∑ s, (M.occupancy π' μ s - M.occupancy π μ s) *
          ∑ a, (π' s a - π s a) * M.polQ π (s, a)|
      ≤ ∑ s, |M.occupancy π' μ s - M.occupancy π μ s| * (δ * C) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hrow s) (abs_nonneg _)
    _ = (∑ s, |M.occupancy π' μ s - M.occupancy π μ s|) * (δ * C) := by rw [Finset.sum_mul]
    _ ≤ M.discount / (1 - M.discount) ^ 2 * δ * (δ * C) :=
        mul_le_mul_of_nonneg_right hocc (mul_nonneg hδ0 hC0)
    _ = M.discount * ‖M.cost‖ / (1 - M.discount) ^ 3 * δ ^ 2 := by
        rw [hC]
        field_simp

/-- **Smoothness in the Euclidean norm**: the first-order remainder is at most
`γ |A| ‖c‖/(1 - γ)³ ‖π' - π‖²`, so the expected cost is `L`-smooth with
`L = 2 γ |A| ‖c‖/(1 - γ)³`. -/
theorem smooth_sq {π π' : S → A → ℝ} (hπ : IsPolicy π) (hπ' : IsPolicy π')
    {μ : StateValues S} (hμ : IsProbabilityRow μ) :
    |M.polCost π' μ - M.polCost π μ - ∑ s, ∑ a, M.polGrad π μ s a * (π' s a - π s a)| ≤
      M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3 *
        ∑ s, ∑ a, (π' s a - π s a) ^ 2 := by
  set Q := ∑ s, ∑ a, (π' s a - π s a) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  set δ := √(Fintype.card A * Q) with hδ
  have hδ2 : δ ^ 2 = Fintype.card A * Q := Real.sq_sqrt (by positivity)
  have hrow : ∀ s, ∑ a, |π' s a - π s a| ≤ δ := by
    intro s
    apply Real.le_sqrt_of_sq_le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |π' s a - π s a|)
      (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq_abs]
      at hcs
    have hle : ∑ a, (π' s a - π s a) ^ 2 ≤ Q :=
      Finset.single_le_sum (f := fun s => ∑ a, (π' s a - π s a) ^ 2)
        (fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ s)
    calc (∑ a, |π' s a - π s a|) ^ 2 ≤ (∑ a, (π' s a - π s a) ^ 2) * Fintype.card A := hcs
      _ ≤ Q * Fintype.card A := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      _ = Fintype.card A * Q := mul_comm _ _
  have h := M.smooth hπ hπ' hμ hrow
  rw [hδ2] at h
  calc _ ≤ M.discount * ‖M.cost‖ / (1 - M.discount) ^ 3 * (Fintype.card A * Q) := h
    _ = _ := by ring

/-- **The policy gradient theorem.** For a parametrization `θ ↦ π_θ` by policies whose
coordinates are differentiable at `θ₀` with derivatives `dπ(s, a)`, the expected cost is
differentiable at `θ₀` with derivative `Σ_{s,a} D^{π_{θ₀}}_μ(s) Q^{π_{θ₀}}(s, a) dπ(s, a)`. -/
theorem hasFDerivAt_polCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pol : E → S → A → ℝ) (hpol : ∀ θ, IsPolicy (pol θ)) {θ₀ : E}
    {dpol : S → A → E →L[ℝ] ℝ} (hd : ∀ s a, HasFDerivAt (fun θ => pol θ s a) (dpol s a) θ₀)
    {μ : StateValues S} (hμ : IsProbabilityRow μ) :
    HasFDerivAt (fun θ => M.polCost (pol θ) μ)
      (∑ s, ∑ a, M.polGrad (pol θ₀) μ s a • dpol s a) θ₀ := by
  set G := M.polGrad (pol θ₀) μ with hG
  set K := M.discount * ‖M.cost‖ / (1 - M.discount) ^ 3 with hK
  set δ : E → ℝ := fun θ => ∑ s, ∑ a, |pol θ s a - pol θ₀ s a| with hδ
  set R : E → ℝ := fun θ => M.polCost (pol θ) μ - M.polCost (pol θ₀) μ -
    ∑ s, ∑ a, G s a * (pol θ s a - pol θ₀ s a) with hR
  -- the remainder is quadratic in `δ`
  have hRδ : ∀ θ, |R θ| ≤ K * δ θ ^ 2 := by
    intro θ
    refine M.smooth (hpol θ₀) (hpol θ) hμ fun s => ?_
    exact Finset.single_le_sum (f := fun s => ∑ a, |pol θ s a - pol θ₀ s a|)
      (fun s _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ s)
  -- `δ = O(‖θ - θ₀‖)` and `δ → 0`
  have hδO : δ =O[𝓝 θ₀] (fun θ => θ - θ₀) := by
    refine IsBigO.fun_sum fun s _ => IsBigO.fun_sum fun a _ => ?_
    exact (hd s a).isBigO_sub.norm_left
  have hδ0 : Tendsto δ (𝓝 θ₀) (𝓝 0) := by
    refine hδO.trans_tendsto ?_
    have h := (continuous_id.sub continuous_const).tendsto θ₀ (f := fun θ : E => θ - θ₀)
    simpa using h
  have hδo : (fun θ => δ θ ^ 2) =o[𝓝 θ₀] (fun θ => θ - θ₀) := by
    have h1 : (fun θ => δ θ * δ θ) =o[𝓝 θ₀] (fun θ => ‖θ - θ₀‖ * 1) :=
      hδO.norm_right.mul_isLittleO (isLittleO_one_iff ℝ |>.mpr hδ0)
    simp only [mul_one, ← sq] at h1
    exact h1.of_norm_right
  have hRo : R =o[𝓝 θ₀] (fun θ => θ - θ₀) := by
    refine IsBigO.trans_isLittleO ?_ hδo
    refine IsBigO.of_bound K (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (δ θ))]
    exact hRδ θ
  -- the linear part
  have hlin : (fun θ => ∑ s, ∑ a, G s a * (pol θ s a - pol θ₀ s a - dpol s a (θ - θ₀))) =o[𝓝 θ₀]
      (fun θ => θ - θ₀) :=
    IsLittleO.fun_sum fun s _ => IsLittleO.fun_sum fun a _ =>
      ((hd s a).isLittleO.const_mul_left (G s a))
  apply HasFDerivAt.of_isLittleO
  refine (hRo.add hlin).congr_left fun θ => ?_
  simp only [hR, sum_apply, smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  ring

end MDP

end

end Lemmata.RL
