module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Expanded
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Two identical copies have switches, five vertices at each row,
and one guard after each row. A loose wire connects the copies.
-/
open Paired

abbrev Venue (J E : Type) := Bool × ((E × Fin 8) ⊕ (J × Fin 5) ⊕ J)

namespace Venue
variable {J E : Type}

def node (b : Bool) (i : E) (x : Fin 8) : Venue J E := (b,.inl (i,x))
def row (b : Bool) (j : J) (x : Fin 5) : Venue J E := (b,.inr (.inl (j,x)))
def guard (b : Bool) (j : J) : Venue J E := (b,.inr (.inr j))

@[simp] lemma node_eq (b c : Bool) (i j : E) (x y : Fin 8) :
    node (J := J) b i x = node c j y ↔ b = c ∧ i = j ∧ x = y := by simp [node]

@[simp] lemma row_eq (b c : Bool) (i j : J) (x y : Fin 5) :
    row (E := E) b i x = row c j y ↔ b = c ∧ i = j ∧ x = y := by simp [row]

@[simp] lemma guard_eq (b c : Bool) (i j : J) :
    guard (E := E) b i = guard c j ↔ b = c ∧ i = j := by simp [guard]

lemma cases (u : Venue J E) (Q : Venue J E → Prop)
    (a : ∀ b i x, Q (node b i x))
    (c : ∀ b j x, Q (row b j x))
    (d : ∀ b j, Q (guard b j)) : Q u := by
  obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
  · exact a b i x
  · exact c b j y
  · exact d b j

def pin (b : Bool) (a : Side E) (k : Bool) : Venue J E :=
  node b a.1 (Town.index a.2 k)

def mode (x : Fin 8) : Bool := decide (x = 2 ∨ x = 5)
def terminal (x : Fin 8) : Bool := decide (x = Town.index (Town.sideOf x) (mode x))
def mid (x : Fin 8) : Bool := decide (x = 1 ∨ x = 6)
def center (t : Bool) : Fin 8 := if t then 6 else 1

@[simp] lemma mode_index : ∀ t k, mode (Town.index t k) = k := by decide
@[simp] lemma terminal_index : ∀ t k, terminal (Town.index t k) = true := by decide
@[simp] lemma mid_index : ∀ t k, mid (Town.index t k) = false := by decide
@[simp] lemma mid_center : ∀ t, mid (center t) = true := by decide

lemma pin_eq (b c : Bool) (a d : Side E) (k l : Bool) :
    pin (J := J) b a k = pin c d l ↔ b = c ∧ a = d ∧ k = l := by
  rw [pin,pin,node_eq]
  constructor
  · rintro ⟨rfl,h,h'⟩
    exact ⟨rfl,Prod.ext h (by simpa using congrArg Town.sideOf h'),
      by simpa using congrArg mode h'⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

def slot (c : Color) : Fin 5 := if c = 0 then 0 else if c = 1 then 3 else 4
def color (x : Fin 5) : Color := if x = 0 then 0 else if x = 3 then 1 else 2
@[simp] lemma color_slot : ∀ c, color (slot c) = c := by decide
@[simp] lemma slot_ne_one : ∀ c, slot c ≠ 1 := by decide
@[simp] lemma slot_ne_two : ∀ c, slot c ≠ 2 := by decide

lemma row_cases (x : Fin 5) : x = 1 ∨ x = 2 ∨ ∃ c, x = slot c := by
  revert x
  decide

def polygon (x y : Fin 5) : Bool :=
  decide (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0))

lemma polygon_comm : ∀ x y, polygon x y = polygon y x := by decide +kernel

lemma sums [Fintype J] [Fintype E] (f : Venue J E → ℕ) :
    (∑ x, f x) = ∑ b, ((∑ i, ∑ x, f (node b i x)) +
      ((∑ j, ∑ y, f (row b j y)) + ∑ j, f (guard b j))) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,node,row,guard]

lemma card [Fintype J] [Fintype E] (he : 2*Fintype.card E = 3*Fintype.card J) :
    Fintype.card (Venue J E) = 36*Fintype.card J := by
  simp [Venue]
  omega

end Venue

end FixedHost.Rank.Graphic
