module

public import Lemmata.RL.Main

@[expose] public section

namespace Lemmata.RLModelMismatch

/-- The simulator is an ordinary finite discounted cost model. -/
abbrev Simulator (S A : Type*) [Fintype S] := RL.MDP S A

export Lemmata.RL (StateValues QTable rowDot rowL1 IsProbabilityRow greedyValues IsGreedy)
namespace Simulator
export Lemmata.RL.MDP (mk)

-- Keep both the qualified projections and field notation of the original simulator.
variable {S A : Type*} [Fintype S] (M : Simulator S A)
@[simp] abbrev discount := RL.MDP.discount M
abbrev discount_nonneg := RL.MDP.discount_nonneg M
abbrev discount_lt_one := RL.MDP.discount_lt_one M
@[simp] abbrev cost := RL.MDP.cost M
@[simp] abbrev nominal := RL.MDP.nominal M
abbrev nominal_prob := RL.MDP.nominal_prob M
end Simulator

variable {S A : Type*} [Fintype S]

/-- Nonempty compact confidence offsets, or the rows obtained by translating those offsets.
Compactness makes all of the support values and directed distances attain their extrema. -/
structure RowSet (S : Type*) [Fintype S] where
  carrier : Set (StateValues S)
  nonempty : carrier.Nonempty
  compact : IsCompact carrier

namespace RowSet

/-- The absolute transition rows `p + u` with `u` in the confidence region. -/
def translate (U : RowSet S) (p : StateValues S) : RowSet S where
  carrier := (fun u => p + u) '' U.carrier
  nonempty := U.nonempty.image _
  compact := U.compact.image (continuous_const.add continuous_id)

/-- The support value of the row set in direction `v`. -/
noncomputable def support (U : RowSet S) (v : StateValues S) : ℝ :=
  sSup ((fun u => rowDot u v) '' U.carrier)

/-- Distance in the sum-of-absolute-values norm to the confidence region. -/
noncomputable def nearestError (U : RowSet S) (v : StateValues S) : ℝ :=
  sInf ((fun u => rowL1 (v - u)) '' U.carrier)

/-- The directed discrepancy from a proxy `V` to the true region `U` (Lemma 3.2). -/
noncomputable def mismatch (U V : RowSet S) : ℝ := sSup (U.nearestError '' V.carrier)

/-- A witness form of the directed discrepancy bound, with no optimization algorithm assumed. -/
def MismatchBound (U V : RowSet S) (β : ℝ) : Prop :=
  ∀ y ∈ V.carrier, ∃ x ∈ U.carrier, rowL1 (y - x) ≤ β

end RowSet

/-- Independent confidence regions for each state-action pair. True translated rows are
probabilities; the proxy removes this constraint and can contain signed rows. -/
structure Uncertainty (M : Simulator S A) where
  trueOffsets : S × A → RowSet S
  proxyOffsets : S × A → RowSet S
  true_subset_proxy : ∀ i, (trueOffsets i).carrier ⊆ (proxyOffsets i).carrier
  true_prob : ∀ i, ∀ u ∈ (trueOffsets i).carrier, IsProbabilityRow (M.nominal i + u)

/-- A common upper bound on the directed discrepancies at all state-action pairs. -/
def Uncertainty.MismatchBound {M : Simulator S A} (C : Uncertainty M) (β : ℝ) : Prop :=
  ∀ i, (C.trueOffsets i).MismatchBound (C.proxyOffsets i) β

/-- The paper's maximum discrepancy over state-action pairs. -/
noncomputable def Uncertainty.beta [Fintype A] [Nonempty S] [Nonempty A]
    {M : Simulator S A} (C : Uncertainty M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (C.trueOffsets i).mismatch (C.proxyOffsets i)

variable [Fintype A] [Nonempty A]

/-- A Bellman evaluation at each state-action pair, with a supplied continuation value. -/
noncomputable def Simulator.bellmanRows (M : Simulator S A) (U : S × A → RowSet S)
    (v : StateValues S) : QTable S A :=
  fun i => M.cost i + M.discount * ((U i).translate (M.nominal i)).support v

/-- The expected robust Q-map for the given confidence offsets. -/
noncomputable def Simulator.bellmanQ (M : Simulator S A) (U : S × A → RowSet S)
    (q : QTable S A) : QTable S A := M.bellmanRows U (greedyValues q)

/-- The robust Bellman map for a supplied stationary policy. -/
noncomputable def Simulator.bellmanPolicy (M : Simulator S A) (U : S × A → RowSet S)
    (π : S → A) (v : StateValues S) : StateValues S := fun s => M.bellmanRows U v (s, π s)

/-- The target in one sampled Q-update, using a supplied next state and the support value of the
center-free confidence region. It does not evaluate the simulator's transition probabilities. -/
noncomputable def Simulator.sampleTarget (M : Simulator S A) (U : S × A → RowSet S)
    (q : QTable S A) (i : S × A) (next : S) : ℝ :=
  M.cost i + M.discount * ((U i).support (greedyValues q) + greedyValues q next)

/-- One coordinate of the relaxed Q-update from a sample. -/
noncomputable def Simulator.sampleUpdate (M : Simulator S A) (U : S × A → RowSet S)
    (step : ℝ) (q : QTable S A) (i : S × A) (next : S) : ℝ :=
  (1 - step) * q i + step * M.sampleTarget U q i next

end Lemmata.RLModelMismatch
