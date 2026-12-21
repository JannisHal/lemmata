module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lemmata.RL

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

/-- A finite discounted cost model for the simulator. The transition rows enter the analysis;
the sampled updates need not know them. -/
structure MDP (S A : Type*) [Fintype S] where
  discount : ℝ
  discount_nonneg : 0 ≤ discount
  discount_lt_one : discount < 1
  cost : QTable S A
  nominal : S × A → StateValues S
  nominal_prob : ∀ i, IsProbabilityRow (nominal i)

variable [Fintype A] [Nonempty A]

/-- The vector of minimum action costs extracted from a Q-table. -/
noncomputable def greedyValues (q : QTable S A) : StateValues S :=
  fun s => Finset.univ.inf' Finset.univ_nonempty fun a => q (s, a)

/-- A stationary policy that attains the action minimum at each state. -/
def IsGreedy (π : S → A) (q : QTable S A) : Prop := ∀ s, q (s, π s) = greedyValues q s

end Lemmata.RL
