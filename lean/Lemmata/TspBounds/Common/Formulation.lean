module

public import Lemmata.TspBounds.Common.Paths
public import Lemmata.BoundedIndependence.FixedHost.PSD.Homogeneous
public import Lemmata.BoundedIndependence.FixedHost.Rank.LP

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A common affine model on selected orders. The point of a selected
order must work for every input. Soundness compares every feasible point
to some genuine cyclic order, equivalently to the tour optimum. -/
noncomputable section
namespace TspCount
open FixedHost FixedHost.Rank FixedHost.Rank.PSD
open Real (exp)
variable {W X Y E : Type} [Fintype W]

structure Represents (D : X → W → W → ℝ) (T : Y → Tour W) (α : ℝ)
    [AddCommGroup E] [Module ℝ E] (ok : E → Prop) where
  point : Y → E
  objective : X → Form E
  feasible : ∀ y, ok (point y)
  exact_on : ∀ x y, (objective x).atPt (point y) = (T y).cost (D x)
  guarantee : ∀ x p, ok p → ∃ C : Tour W, C.cost (D x) ≤ α * (objective x).atPt p

def Lower (D : X → W → W → ℝ) (T : Y → Tour W) (α r : ℝ) : Prop :=
  ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R],
   (∀ H : R → Form E, Represents D T α (Feasible H) → r ≤ Fintype.card R) ∧
   (∀ Q : Pencil E R, Represents D T α Q.ok → r ≤ Fintype.card R)

end TspCount
