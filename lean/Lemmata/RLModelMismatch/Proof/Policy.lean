module

public import Lemmata.RLModelMismatch.Proof.Bellman

@[expose] public section

namespace Lemmata.RLModelMismatch

open Function Filter
open scoped Topology

section Order

variable {I : Type*} [Fintype I] {F : (I → ℝ) → (I → ℝ)} {k : NNReal}

private lemma fixed_le_of_map_le (hc : ContractingWith k F) (hm : Monotone F)
    {x z : I → ℝ} (hx : F x ≤ x) (hz : IsFixedPt F z) : z ≤ x := by
  have hiter : ∀ n : ℕ, (F^[n] x) ≤ x := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (hm ih).trans hx
  have ht : Tendsto (fun n => F^[n] x) atTop (𝓝 z) := by
    rw [hc.fixedPoint_unique hz]
    exact hc.tendsto_iterate_fixedPoint x
  intro i
  exact le_of_tendsto (tendsto_pi_nhds.mp ht i) (Eventually.of_forall fun n => hiter n i)

private lemma le_fixed_of_le_map (hc : ContractingWith k F) (hm : Monotone F)
    {x z : I → ℝ} (hx : x ≤ F x) (hz : IsFixedPt F z) : x ≤ z := by
  have hiter : ∀ n : ℕ, x ≤ (F^[n] x) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hx.trans (hm ih)
  have ht : Tendsto (fun n => F^[n] x) atTop (𝓝 z) := by
    rw [hc.fixedPoint_unique hz]
    exact hc.tendsto_iterate_fixedPoint x
  intro i
  exact ge_of_tendsto (tendsto_pi_nhds.mp ht i) (Eventually.of_forall fun n => hiter n i)

end Order

namespace Uncertainty

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {M : Simulator S A} (C : Uncertainty M)

/-- The proxy is conservative at its fixed point, even when its signed rows destroy
monotonicity of the proxy operator. Only the true operator is used in the order argument. -/
theorem true_q_le_proxy {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    {q qhat : QTable S A} (hq : IsFixedPt (M.bellmanQ C.trueOffsets) q)
    (hhat : IsFixedPt (M.bellmanQ C.proxyOffsets) qhat) : q ≤ qhat := by
  apply fixed_le_of_map_le C.true_q_contracting C.true_q_mono _ hq
  intro i
  have h := (C.bellmanQ_gap hβ hnear qhat i).1
  rw [hhat.eq] at h
  exact sub_nonneg.mp h

omit [Nonempty A] in
lemma true_policy_contracting (π : S → A) :
    ContractingWith (⟨M.discount, M.discount_nonneg⟩ : NNReal) (M.bellmanPolicy C.trueOffsets π) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖M.bellmanPolicy C.trueOffsets π v - M.bellmanPolicy C.trueOffsets π w‖ ≤
    M.discount * ‖v - w‖
  simpa only [mul_one] using M.bellmanPolicy_lipschitz C.trueOffsets (show 0 ≤ (1 : ℝ) by norm_num)
    C.true_mass π v w

/-- The stationary policy's value as the fixed point of its true robust Bellman map. -/
noncomputable def policyValue (π : S → A) : StateValues S :=
  ContractingWith.fixedPoint _ (C.true_policy_contracting π)

omit [Nonempty A] in
lemma policyValue_fixed (π : S → A) :
    IsFixedPt (M.bellmanPolicy C.trueOffsets π) (C.policyValue π) :=
  (C.true_policy_contracting π).fixedPoint_isFixedPt

omit [Fintype A] [Nonempty A] in
lemma true_policy_mono (π : S → A) : Monotone (M.bellmanPolicy C.trueOffsets π) :=
  fun _ _ h s => C.true_rows_mono h (s, π s)

/-- Greedy evaluation of a true Bellman fixed point attains its minimum action values. -/
theorem greedy_policy_value {q : QTable S A} (hq : IsFixedPt (M.bellmanQ C.trueOffsets) q)
    {π : S → A} (hπ : IsGreedy π q) : C.policyValue π = greedyValues q := by
  symm
  apply (C.true_policy_contracting π).fixedPoint_unique
  funext s
  exact (congrFun hq.eq (s, π s)).trans (hπ s)

/-- The minimum values from a true Q-fixed point are no larger than the robust evaluation
fixed point of any stationary policy. -/
theorem optimal_le_policy_value {q : QTable S A} (hq : IsFixedPt (M.bellmanQ C.trueOffsets) q)
    (π : S → A) : greedyValues q ≤ C.policyValue π := by
  apply le_fixed_of_le_map (C.true_policy_contracting π) (C.true_policy_mono π) _
    (C.policyValue_fixed π)
  intro s
  change greedyValues q s ≤ M.bellmanQ C.trueOffsets q (s, π s)
  rw [hq.eq]
  exact greedyValues_le q s (π s)

/-- A policy greedy for an upper approximation to the true Q-table has a value-loss bound
with a single copy of the sup-norm Q error. This is a policy comparison, not the paper's
definition of relative Q-factor error. -/
theorem greedy_policy_loss {q qhat : QTable S A} (hq : IsFixedPt (M.bellmanQ C.trueOffsets) q)
    (hupper : q ≤ qhat) {π : S → A} (hπ : IsGreedy π qhat) :
    ‖C.policyValue π - greedyValues q‖ ≤ ‖qhat - q‖ / (1 - M.discount) := by
  have hres : ‖M.bellmanPolicy C.trueOffsets π (greedyValues q) - greedyValues q‖ ≤ ‖qhat - q‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro s
    have heq : M.bellmanPolicy C.trueOffsets π (greedyValues q) s = q (s, π s) :=
      congrFun hq.eq (s, π s)
    rw [Pi.sub_apply, Real.norm_eq_abs, heq, abs_of_nonneg (sub_nonneg.mpr (greedyValues_le q s _))]
    have hnorm : |greedyValues qhat s - greedyValues q s| ≤ ‖greedyValues qhat - greedyValues q‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (greedyValues qhat - greedyValues q) s
    calc
      q (s, π s) - greedyValues q s ≤ qhat (s, π s) - greedyValues q s :=
        sub_le_sub_right (hupper (s, π s)) _
      _ = greedyValues qhat s - greedyValues q s := by rw [hπ s]
      _ ≤ ‖qhat - q‖ :=
        (le_abs_self _).trans (hnorm.trans (greedyValues_nonexpansive qhat q))
  calc
    ‖C.policyValue π - greedyValues q‖ = dist (greedyValues q) (C.policyValue π) := by
      rw [dist_eq_norm, norm_sub_rev]
    _ ≤ dist (greedyValues q) (M.bellmanPolicy C.trueOffsets π (greedyValues q)) / (1 - M.discount) :=
      (C.true_policy_contracting π).dist_le_of_fixedPoint _ (C.policyValue_fixed π)
    _ ≤ _ := by
      apply (div_le_div_iff_of_pos_right (sub_pos.mpr M.discount_lt_one)).mpr
      rw [dist_eq_norm, norm_sub_rev]
      exact hres

end Uncertainty

end Lemmata.RLModelMismatch
