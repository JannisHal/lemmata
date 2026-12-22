module

public import Lemmata.ExtendedFormulations.Defs.Problem
public import Mathlib

/-!
# The traveling salesman problem in visit order

`π i` is the city visited at time `i`, not the successor of city `i`.
The last step returns to `π 0`. The two complexities below use the archive's
optimization-problem definitions, including the free affine subspace.
-/

@[expose] public noncomputable section

namespace Lemmata.TspBounds
open Lemmata.ExtendedFormulations Finset

variable {N : ℕ} {I : Type}

/-- The city at position `i` is followed by the city at position `i+1` modulo `N`. -/
def cost (D : Fin N → Fin N → ℝ) (π : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i, D (π i) (π (finRotate N i))

/-- The minimum over all visit orders, including rotations and reversals. -/
def optimum (D : Fin N → Fin N → ℝ) : ℝ := univ.inf' univ_nonempty (cost D)

/-- At every factor up to `a` (inclusive), a common LP needs at least `exp(cN)`
inequalities and a common real SDP needs matrix order at least `exp(cN)`.
The instance label type is fixed before the choice of formulation. -/
def Requires (D : I → Fin N → Fin N → ℝ) (c a : ℝ) : Prop :=
  ∀ α : ℝ, 1 ≤ α → α ≤ a →
    let val := fun i => cost (D i)
    let opt := fun i => optimum (D i)
    let target := fun i => opt i / α
    (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcLP (-1) val target opt ∧
    (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcSDP (-1) val target opt

/-- Genuine symmetric distances, with zero only on the diagonal. -/
def IsMetric (D : Fin N → Fin N → ℝ) : Prop :=
  (∀ i j, 0 ≤ D i j) ∧ (∀ i j, D i j = 0 ↔ i = j) ∧
  (∀ i j, D i j = D j i) ∧ (∀ i j k, D i k ≤ D i j + D j k)

/-- Only four *other* cities may be at distance one. -/
def Sparse (D : Fin N → Fin N → ℝ) : Prop := by
  classical
  exact IsMetric D ∧ (∀ i j, i ≠ j → D i j = 1 ∨ D i j = 2) ∧
    ∀ i, (univ.filter (fun j => D i j = 1)).card ≤ 4

/-- All sufficiently large orders, not just an unbounded sequence of them. -/
def BinaryBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Requires (fun D : {D : Fin N → Fin N → ℝ // Sparse D} => D.val) c 1.008994 ∧
    Requires (fun D : {D : Fin N → Fin N → ℝ // IsMetric D} => D.val) c 1.008994

end Lemmata.TspBounds
