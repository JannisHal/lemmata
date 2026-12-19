module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace Lemmata.RLModelMismatch

open scoped BigOperators

abbrev StateValues (S : Type*) := S → ℝ
abbrev QTable (S A : Type*) := S × A → ℝ

variable {S A : Type*} [Fintype S]

/-- The expected value of a row when it is a probability vector. We also use it for signed rows. -/
def rowDot (p v : StateValues S) : ℝ := ∑ j, p j * v j

/-- An explicit sum, since the norm on the space of finite real-valued functions is the sup norm. -/
def rowL1 (p : StateValues S) : ℝ := ∑ j, |p j|

/-- A stochastic row in finite-function coordinates. -/
def IsProbabilityRow (p : StateValues S) : Prop := (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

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

/-- A finite discounted cost model for the simulator. The transition rows enter the analysis;
the sampled updates need not know them. -/
structure Simulator (S A : Type*) [Fintype S] where
  discount : ℝ
  discount_nonneg : 0 ≤ discount
  discount_lt_one : discount < 1
  cost : QTable S A
  nominal : S × A → StateValues S
  nominal_prob : ∀ i, IsProbabilityRow (nominal i)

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

/-- The vector of minimum action costs extracted from a Q-table. -/
noncomputable def greedyValues (q : QTable S A) : StateValues S :=
  fun s => Finset.univ.inf' Finset.univ_nonempty fun a => q (s, a)

/-- A stationary policy that attains the action minimum at each state. -/
def IsGreedy (π : S → A) (q : QTable S A) : Prop := ∀ s, q (s, π s) = greedyValues q s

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
