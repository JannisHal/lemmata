module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Ideal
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
After the two guard edges have been fixed, the other three
external choices on a row have even parity. In each of the
four cases delete the indicated edges of the pentagon.
-/
namespace Pentagon

def triple (a b c : Bool) (x : Color) : Bool :=
  if x = 0 then a else if x = 1 then b else c

lemma triple_eq (r : Cube Color) : triple (r 0) (r 1) (r 2) = r := by
  funext i
  fin_cases i <;> simp [triple]

def active (r : Cube Color) (x : Fin 5) : Bool :=
  if x = 1 ∨ x = 2 then true else r (color x)

def between (x y i j : Fin 5) : Bool :=
  decide (x = i ∧ y = j ∨ x = j ∧ y = i)

def drop (r : Cube Color) (x y : Fin 5) : Bool :=
  if r 0 then
    if r 1 then between x y 0 1 || between x y 2 3
    else between x y 0 4 || between x y 1 2
  else if r 1 then between x y 3 4 || between x y 1 2
  else between x y 1 2

def keep (r : Cube Color) (x y : Fin 5) := polygon x y && !drop r x y

lemma sub {r : Cube Color} {x y : Fin 5} (h : keep r x y) : polygon x y :=
  (Bool.and_eq_true _ _ |>.mp h).1

lemma comm (r : Cube Color) (x y : Fin 5) : keep r x y = keep r y x := by
  have he (i j) : between x y i j = between y x i j := by simp [between,and_comm,or_comm]
  simp only [keep,drop,he,polygon_comm x y]

lemma zero (r : Cube Color) (x : Fin 5) : keep r x x = false := by
  have h : ∀ i, polygon i i = false := by decide
  simp [keep,h]

lemma degree (r : Cube Color) (hr : parity univ r = false) (x : Fin 5) :
    (univ.filter fun y => keep r x y).card + (active r x).toNat = 2 := by
  have hh : ∀ a b c, parity univ (triple a b c) = false → ∀ x,
      (univ.filter fun y => keep (triple a b c) x y).card +
        (active (triple a b c) x).toNat = 2 := by decide +kernel
  simpa only [triple_eq] using hh (r 0) (r 1) (r 2) (by rwa [triple_eq]) x

def Linked (r : Cube Color) (T : Finset (Fin 5)) : Prop :=
  ∀ x ∈ T, ∀ y, keep r x y → y ∈ T

lemma exits (r : Cube Color) (hr : parity univ r = false)
    (T : Finset (Fin 5)) (ht : T.Nonempty) (hc : Linked r T) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ active r x ∧ active r y := by
  have hh : ∀ a b c, parity univ (triple a b c) = false →
      ∀ T : Finset (Fin 5), T.Nonempty →
        (∀ x ∈ T, ∀ y, keep (triple a b c) x y → y ∈ T) →
        ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ active (triple a b c) x ∧ active (triple a b c) y := by
    decide +kernel
  have he := hh (r 0) (r 1) (r 2) (by rwa [triple_eq]) T ht
  rw [triple_eq] at he
  exact he hc

end Pentagon

end FixedHost.Rank.Graphic
