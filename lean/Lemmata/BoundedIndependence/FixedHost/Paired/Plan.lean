module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Wires
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Structural data for the paired graph. The row sides are in bijection
with the three slots at every equation. Both sides of a switch have
one common color. The switch order and that bijection are fixed before
the target bits are chosen.
-/

structure Plan (J E X : Type) [DecidableEq E] where
  G : Cubic J E X
  O : Order E
  color : E → Color
  face : Side E ≃ (J × Color)
  second : ∀ a, (face a).2 = color a.1
  rows : ∀ j, G.row j = univ.image (fun c => (face.symm (j,c)).1)

namespace Plan
variable {J E X H : Type} [DecidableEq E] (P : Plan J E X)

abbrev atRow (j : J) (c : Color) : Side E := P.face.symm (j,c)
abbrev row (a : Side E) := (P.face a).1

@[simp] lemma color_at (j : J) (c : Color) : P.color (P.atRow j c).1 = c := by
  rw [← P.second]
  simp [atRow]

@[simp] lemma row_at (j : J) (c : Color) : P.row (P.atRow j c) = j := by
  simp [row,atRow]

@[simp] lemma at_row (a : Side E) : P.atRow (P.row a) (P.color a.1) = a := by
  rw [← P.second a]
  simp [row,atRow]

lemma eq_of_row {a b : Side E} (hr : P.row a = P.row b)
    (hc : P.color a.1 = P.color b.1) : a = b := by
  apply P.face.injective
  exact Prod.ext hr (by rw [P.second,P.second,hc])

lemma at_inj (j : J) : Function.Injective (fun c => (P.atRow j c).1) := by
  intro c d h
  exact (P.color_at j c).symm.trans ((congrArg P.color h).trans (P.color_at j d))

lemma incident (i : E) (j : J) : i ∈ P.G.row j ↔ ∃ a : Side E, P.row a = j ∧ a.1 = i := by
  rw [P.rows,mem_image]
  constructor
  · rintro ⟨c,_,hc⟩
    exact ⟨P.atRow j c,P.row_at j c,hc⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨P.color a.1,mem_univ _,congrArg Prod.fst (P.at_row a)⟩

lemma parity_eq (j : J) (w : Cube E) :
    parity (P.G.row j) w = parity univ (fun c => w (P.atRow j c).1) := by
  rw [parity,P.rows,sum_image (P.at_inj j).injOn]
  rfl

def Signals (b : Cube J) (s : Side E → Bool) : Prop :=
  (∀ j, parity univ (fun c => s (P.atRow j c)) = b j) ∧
  (∀ ⦃a a'⦄, P.O.wire a a' → s a = s a')

def Valid (w : Cube E) : Prop := ∀ i, w (P.O.prev i) = w i

def Reports (w : Cube E) (s : Side E → Bool) (a : Side E) : Bool := w a.1 ^^ s a

def RealizesInput (b : Cube J) (w : Cube E) : Prop :=
  P.Valid w ∧ ∀ j, parity (P.G.row j) w = b j

lemma even {b : Cube J} {w : Cube E} {s : Side E → Bool}
    (hs : P.Signals b s) (hw : P.RealizesInput b w) (j : J) :
    parity univ (fun c => Reports w s (P.atRow j c)) = false := by
  rw [show (fun c => Reports w s (P.atRow j c)) =
        (fun c => w (P.atRow j c).1 ^^ s (P.atRow j c)) from rfl,
      sum_xor,hs.1,← P.parity_eq,hw.2]
  simp

lemma agrees {b : Cube J} {w : Cube E} {s : Side E → Bool}
    (hs : P.Signals b s) (hw : P.RealizesInput b w) {a a' : Side E}
    (h : P.O.wire a a') : Reports w s a = Reports w s a' := by
  have he : w a.1 = w a'.1 := by
    rcases h with h|h
    · rw [← h.2.2.1,hw.1 _]
    · rw [← h.2.2.1,hw.1 _]
  rw [Reports,Reports,hs.2 h,he]

structure Lift [Group H] {g : ℕ} (A : Alphabet H g) where
  coord : J → H
  turn : ∀ a, coord (P.row (other a)) = coord (P.row a) * A.step (P.color a.1,false)
  wire : ∀ {a b}, P.O.wire a b →
    coord (P.row b) = coord (P.row a) * A.step (P.color a.1,true)

end Plan

end FixedHost.Rank.Paired
