module

public import Lemmata.RLModelMismatch.Proof.Policy
public import Lemmata.RLModelMismatch.Proof.Sampling
public import Lemmata.RLModelMismatch.Proof.Example
public import Lemmata.RLModelMismatch.Proof.Nominal
public import Lemmata.RLModelMismatch.Proof.ProjectedExample
public import Lemmata.RLModelMismatch.Proof.LinearExample
public import Lemmata.RLModelMismatch.Proof.Sarsa
public import Lemmata.RLModelMismatch.Proof.Trace
public import Lemmata.RLModelMismatch.Proof.TraceExample
public import Lemmata.RLModelMismatch.Proof.TDCFailure
public import Lemmata.RLModelMismatch.Proof.TrapLimit
public import Lemmata.RLModelMismatch.Proof.RobustNonlinear
public import Lemmata.RLModelMismatch.Proof.GTDExample
public import Lemmata.RLModelMismatch.Proof.RobustGTD
public import Lemmata.RLModelMismatch.Proof.OnlineLoss
public import Lemmata.RLModelMismatch.Proof.SparseClock
public import Lemmata.RLModelMismatch.Proof.SampledTrace
public import Lemmata.RLModelMismatch.Proof.StoppedExample
public import Lemmata.RLModelMismatch.Proof.TraceRepair
public import Lemmata.RLModelMismatch.Proof.Deployment
public import Lemmata.RLModelMismatch.Proof.Coupled

@[expose] public section

namespace Lemmata.RLModelMismatch

open Function Filter
open scoped Topology

-- DOCS_BEGIN_MAIN
/-- The two Bellman maps have unique fixed points, and the respective deterministic
iterations from any initial table tend to them. -/
theorem tabular_fixed_points {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : Simulator S A} (C : Uncertainty M) {β : ℝ} (hβ : 0 ≤ β)
    (hnear : C.MismatchBound β) (hsmall : M.discount * (1 + β) < 1) :
    (∃ q, IsFixedPt (M.bellmanQ C.trueOffsets) q ∧
      (∀ w, IsFixedPt (M.bellmanQ C.trueOffsets) w → w = q) ∧
      ∀ q₀, Tendsto (fun n => (M.bellmanQ C.trueOffsets)^[n] q₀) atTop (𝓝 q)) ∧
    (∃ q, IsFixedPt (M.bellmanQ C.proxyOffsets) q ∧
      (∀ w, IsFixedPt (M.bellmanQ C.proxyOffsets) w → w = q) ∧
      ∀ q₀, Tendsto (fun n => (M.bellmanQ C.proxyOffsets)^[n] q₀) atTop (𝓝 q)) := by
  exact ⟨⟨C.robustQ, C.robustQ_fixed,
    fun _ hq => C.true_q_contracting.fixedPoint_unique hq, C.robustQ_iteration⟩,
    ⟨C.proxyQ hβ hnear hsmall, C.proxyQ_fixed hβ hnear hsmall,
      fun _ hq => (C.proxy_q_contracting hβ hnear hsmall).fixedPoint_unique hq,
      C.proxyQ_iteration hβ hnear hsmall⟩⟩

/-- The fixed-point part of Theorem 3.3 at the paper's maximum discrepancy. -/
theorem tabular_q_bias {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {M : Simulator S A} (C : Uncertainty M) (hsmall : M.discount * (1 + C.beta) < 1) :
    ‖C.proxyQ C.beta_nonneg C.mismatchBound_beta hsmall - C.robustQ‖ ≤
      M.discount * C.beta * ‖C.robustQ‖ / (1 - M.discount * (1 + C.beta)) :=
  C.proxy_bias C.beta_nonneg C.mismatchBound_beta hsmall C.robustQ_fixed
    (C.proxyQ_fixed C.beta_nonneg C.mismatchBound_beta hsmall)

/-- A true Q-fixed point gives the minimum of the stationary robust Bellman evaluations;
any greedy policy attains it. -/
theorem stationary_greedy_optimal {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : Simulator S A} (C : Uncertainty M) {q : QTable S A}
    (hq : IsFixedPt (M.bellmanQ C.trueOffsets) q) :
    (∀ π, greedyValues q ≤ C.policyValue π) ∧
    (∃ π, IsGreedy π q) ∧ (∀ π, IsGreedy π q → C.policyValue π = greedyValues q) :=
  ⟨C.optimal_le_policy_value hq, exists_greedy q, fun _ => C.greedy_policy_value hq⟩
-- DOCS_END_MAIN

end Lemmata.RLModelMismatch
