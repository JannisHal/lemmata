module

public import Lemmata.BoundedIndependence.FixedHost.Local.Prices
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Local
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Allow an arbitrary promise on the instance. The formulation only has
to assign costs on that promise. Variables, feasible points, and the
encoding of each tour must still be shared.
-/
variable {N : ℕ} {E R : Type} [AddCommGroup E] [Module ℝ E] {α : ℝ}

structure LPOn (Q : Pricing (Fin N) → Prop) (E R : Type)
    [AddCommGroup E] [Module ℝ E] (α : ℝ) where
  H : R → Form E
  point : Circuit (Fin N) → E
  cost : Subtype Q → Form E
  feasible : ∀ C, Feasible H (point C)
  exact_on : ∀ D C, 2 * (cost D).atPt (point C) = (C.twiceCost D.val : ℝ)
  guarantee : ∀ D p, Feasible H p →
    ∃ C : Circuit (Fin N), (C.twiceCost D.val : ℝ) ≤ 2*α*(cost D).atPt p

structure SDPOn (Q : Pricing (Fin N) → Prop) (E R : Type)
    [AddCommGroup E] [Module ℝ E] (α : ℝ) where
  pencil : PSD.Pencil E R
  point : Circuit (Fin N) → E
  cost : Subtype Q → Form E
  feasible : ∀ C, pencil.ok (point C)
  exact_on : ∀ D C, 2 * (cost D).atPt (point C) = (C.twiceCost D.val : ℝ)
  guarantee : ∀ D p, pencil.ok p →
    ∃ C : Circuit (Fin N), (C.twiceCost D.val : ℝ) ≤ 2*α*(cost D).atPt p

def restrictLP (Q : Pricing (Fin N) → Prop) (P : TourLP N E R α) : LPOn Q E R α where
  H := P.H
  point := P.point
  cost D := P.cost D.val
  feasible := P.feasible
  exact_on D := P.exact_on D.val
  guarantee D := P.guarantee D.val

def restrictSDP (Q : Pricing (Fin N) → Prop) (P : PSD.TourSDP N E R α) : SDPOn Q E R α where
  pencil := P.pencil
  point := P.point
  cost D := P.cost D.val
  feasible := P.feasible
  exact_on D := P.exact_on D.val
  guarantee D := P.guarantee D.val

end FixedHost.Rank.Local
