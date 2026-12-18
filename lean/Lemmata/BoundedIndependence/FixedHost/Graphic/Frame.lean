module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Mate
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue

/-!
Fixed incidence and rail order, variable assignment of roles to
the four physical terminals, and a pattern of edges. We use both
the full pattern and a particular factor selected on a yes input.
-/
structure Frame (J E X : Type) [DecidableEq E] where
  P : Plan J E X
  R : Equiv.Perm J

structure Pattern (J E : Type) where
  inner : E → Fin 8 → Fin 8 → Bool
  ring : J → Fin 5 → Fin 5 → Bool
  use : E → Bool → Bool

def full (J E : Type) : Pattern J E where
  inner _ := Town.adjacent
  ring _ := polygon
  use _ _ := true

namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)

def contact (b : Bool) (a : Side E) : Venue J E := row b (F.P.row a) (slot (F.P.color a.1))

def peer (b : Bool) (a : Side E) : Venue J E :=
  let d := mate F.P.O b a
  pin d.1 d.2 (s d.2)

def target (b : Bool) (a : Side E) (k : Bool) : Venue J E :=
  if k = s a then F.peer s b a else F.contact b a

def ray (b : Bool) (j : J) (x : Fin 5) : Venue J E :=
  if x = 1 then guard b (F.R.symm j)
  else if x = 2 then guard b j
  else let a := F.P.atRow j (color x)
       pin b a (!(s a))

def exitAt (j : J) (x : Fin 5) : Bool :=
  if x = 1 ∨ x = 2 then true
  else let a := F.P.atRow j (color x)
       K.use a.1 (!(s a))

@[simp] lemma target_own (b : Bool) (a : Side E) : F.target s b a (s a) = F.peer s b a :=
  by simp [target]

@[simp] lemma target_row (b : Bool) (a : Side E) : F.target s b a (!s a) = F.contact b a :=
  by simp [target]

@[simp] lemma ray_one (b : Bool) (j : J) : F.ray s b j 1 = guard b (F.R.symm j) :=
  by simp [ray]

@[simp] lemma ray_two (b : Bool) (j : J) : F.ray s b j 2 = guard b j :=
  by simp [ray]

@[simp] lemma ray_slot (b : Bool) (j : J) (c : Color) :
    F.ray s b j (slot c) = pin b (F.P.atRow j c) (!s (F.P.atRow j c)) :=
  by simp [ray]

@[simp] lemma exit_one (j : J) : F.exitAt s K j 1 = true := by simp [exitAt]
@[simp] lemma exit_two (j : J) : F.exitAt s K j 2 = true := by simp [exitAt]

@[simp] lemma exit_slot (j : J) (c : Color) :
    F.exitAt s K j (slot c) = K.use (F.P.atRow j c).1 (!s (F.P.atRow j c)) :=
  by simp [exitAt]

@[simp] lemma exit_full (j : J) (x : Fin 5) : F.exitAt s (full J E) j x = true :=
  by simp [exitAt,full]

lemma off_node (b : Bool) (a : Side E) (k : Bool) (x : Fin 8) :
    F.target s b a k ≠ node b a.1 x := by
  simp only [target]
  split
  · have hh := mate_diff F.P.O b a
    simp only [peer,pin,ne_eq,node_eq]
    tauto
  · simp [contact,row,node]

lemma off_row (b : Bool) (j : J) (x y : Fin 5) :
    F.ray s b j x ≠ row b j y := by
  simp only [ray]
  split_ifs <;> simp [Venue.guard,row,pin,node]

def Move : Venue J E → Venue J E → Prop
  | (b,.inl (i,x)), v =>
    (∃ y, K.inner i x y ∧ v = node b i y) ∨
    (terminal x ∧ K.use i (mode x) ∧ v = F.target s b (i,Town.sideOf x) (mode x))
  | (b,.inr (.inl (j,x))), v =>
    (∃ y, K.ring j x y ∧ v = row b j y) ∨
    (F.exitAt s K j x ∧ v = F.ray s b j x)
  | (b,.inr (.inr j)), v =>
    v = row b j 2 ∨ v = row b (F.R j) 1

structure Consistent : Prop where
  inner : ∀ i x y, K.inner i x y = K.inner i y x
  ring : ∀ j x y, K.ring j x y = K.ring j y x
  inner_zero : ∀ i x, K.inner i x x = false
  ring_zero : ∀ j x, K.ring j x x = false
  wire : ∀ a d, F.P.O.wire a d → K.use a.1 (s a) = K.use d.1 (s d)

lemma all_ok : F.Consistent s (full J E) where
  inner _ := Town.adjacent_symm
  ring _ := polygon_comm
  inner_zero _ := by change ∀ x, Town.adjacent x x = false; decide
  ring_zero _ := by change ∀ x, polygon x x = false; decide
  wire _ _ _ := rfl

end Frame

end FixedHost.Rank.Graphic
