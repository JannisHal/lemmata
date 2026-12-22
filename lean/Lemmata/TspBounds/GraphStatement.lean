module

public import Lemmata.TspBounds.Statement
public import Lemmata.BoundedIndependence.FixedHost.Graphic.Promise

/-! Graph prices and promises. `Within` is the published fixed-host promise:
connected, bridgeless, maximum degree three, cubic if requested, and every
host edge has a detour of length at most eleven. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence.FixedHost.Rank.Graphic

/-- The rule can depend on the pair of cities but must be fixed across graphs.
It need not preserve triangle inequalities. Identity and common caps do. -/
structure Rule (V : Type) where
  price : V → V → ℝ → ℝ
  symm : ∀ i j x, price i j x = price j i x
  range : ∀ i j x, 0 ≤ x → min 2 x ≤ price i j x ∧ price i j x ≤ x

/-- Apply the chosen pair prices to unweighted shortest-path distances. -/
def Rule.dist {V : Type} (R : Rule V) (G : SimpleGraph V) (i j : V) : ℝ :=
  R.price i j (G.dist i j)

/-- Only the cubic class requires even order. -/
def graphicFactor (regular : Bool) : ℝ := if regular then 1.003597 else 1.005995

/-- The same host works for every admissible distance rule. The label family
may be exactly the host promise, or any larger family. -/
def RobustBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (regular : Bool),
    N₀ ≤ N → (regular = true → N % 2 = 0) →
    ∃ B : SimpleGraph (Fin N), AtMostFour B ∧ Nonempty (Subtype (Within B regular)) ∧
      ∀ Q : SimpleGraph (Fin N) → Prop, (∀ G, Within B regular G → Q G) →
        ∀ R : Rule (Fin N), Requires (fun G : Subtype Q => R.dist G.val) c (graphicFactor regular)

/-- A metric specialization: full distances and every common cap at least two.
The host and exponent are chosen before the cap and the formulation. -/
def GraphicBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (regular : Bool),
    N₀ ≤ N → (regular = true → N % 2 = 0) →
    ∃ B : SimpleGraph (Fin N), AtMostFour B ∧ Nonempty (Subtype (Within B regular)) ∧
      (let W := Subtype (Within B regular)
       Requires (fun G : W => fun i j => (G.val.dist i j : ℝ)) c (graphicFactor regular) ∧
       ∀ t : ℝ, 2 ≤ t → Requires (fun G : W => fun i j => min t (G.val.dist i j : ℝ))
         c (graphicFactor regular))

/-- A finite nonempty list of hard matrices, all meeting the specified promise. -/
def MetricFamily (N : ℕ) (c a : ℝ) (P : (Fin N → Fin N → ℝ) → Prop) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ D : Fin n → Fin N → Fin N → ℝ, (∀ i, P (D i)) ∧ Requires D c a

/-- A finite nonempty list of hard graphs on one host. Here we use full distances. -/
def GraphFamily (N k : ℕ) (reg : Bool) (c a : ℝ) : Prop :=
  ∃ B : SimpleGraph (Fin N), AtMostFour B ∧ ∃ n : ℕ, 0 < n ∧
    ∃ G : Fin n → SimpleGraph (Fin N),
      (∀ i, Allowed reg (G i) ∧ G i ≤ B ∧ ∀ u v, B.Adj u v → (G i).dist u v ≤ k) ∧
      Requires (fun i u v => ((G i).dist u v : ℝ)) c a

/-- A single exponent and threshold suffice for all four promises. -/
def FiniteBounds (k : ℕ) (general sparse subcubic cubic : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    MetricFamily N c general (fun D => IsMetric D ∧ ∀ i j, ∃ d : ℕ, D i j = d) ∧
    MetricFamily N c sparse Sparse ∧ GraphFamily N k false c subcubic ∧
    (N % 2 = 0 → GraphFamily N k true c cubic)

end Lemmata.TspBounds
