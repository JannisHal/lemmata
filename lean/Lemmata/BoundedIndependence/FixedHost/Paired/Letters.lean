module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Far
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
A finite group of involutions in which no nonempty word with distinct
consecutive letters and length at most g is the identity. Use the action
on the finite ball of reduced words and then the regular group action.
-/
abbrev Color := Fin 3
abbrev Letter := Color × Bool

structure Alphabet (H : Type) [Group H] (g : ℕ) where
  step : Letter → H
  twice : ∀ a, step a * step a = 1
  long : ∀ w : List Letter, w ≠ [] → w.IsChain (· ≠ ·) →
    (w.map step).prod = 1 → g < w.length

namespace Ball

variable {g : ℕ}
abbrev State (g : ℕ) := {w : List Letter // w.length ≤ g ∧ w.IsChain (· ≠ ·)}

instance ballFinite (g : ℕ) : Fintype (State g) := by
  let f : State g → (Fin g → Option Letter) := fun w i => w.val[i.val]?
  apply Fintype.ofInjective f
  intro a b hab
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases h : i < g
  · exact congrFun hab ⟨i,h⟩
  rw [List.getElem?_eq_none (a.property.1.trans (le_of_not_gt h)),
      List.getElem?_eq_none (b.property.1.trans (le_of_not_gt h))]

def push (g : ℕ) (a : Letter) (w : List Letter) :=
  if w.head? = some a then w.tail else if w.length < g then a :: w else w

lemma push_valid (a : Letter) (w : State g) :
    (push g a w.val).length ≤ g ∧ (push g a w.val).IsChain (· ≠ ·) := by
  have hw := w.property
  unfold push
  split
  · exact ⟨by rw [List.length_tail]; omega,hw.2.tail⟩
  next h =>
    split
    · refine ⟨by rw [List.length_cons]; omega,hw.2.cons ?_⟩
      intro b hb he
      subst b
      exact h hb
    · exact hw

lemma pop_push (a : Letter) (w : List Letter) (hw : (a :: w).IsChain (· ≠ ·))
    (hl : (a :: w).length ≤ g) : push g a w = a :: w := by
  have he : w.head? ≠ some a := fun h =>
    (List.isChain_cons.mp hw).1 a h rfl
  rw [List.length_cons] at hl
  simp [push,he,show w.length < g by omega]

lemma undo (a : Letter) (w : State g) : push g a (push g a w.val) = w.val := by
  obtain ⟨w,hl,hw⟩ := w
  change push g a (push g a w) = w
  by_cases h : w.head? = some a
  · obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp h
    rw [show push g a (a::l) = l by simp [push],pop_push a l hw hl]
  by_cases he : w.length < g <;> simp [push,h,he]

abbrev GroupOf (g : ℕ) := Equiv.Perm (State g)

def step (g : ℕ) (a : Letter) : GroupOf g :=
  Function.Involutive.toPerm (fun w : State g => ⟨push g a w.val,push_valid a w⟩)
    (fun w => Subtype.ext (undo a w))

lemma twice (a : Letter) : step g a * step g a = 1 := by
  apply Equiv.Perm.ext
  intro w
  apply Subtype.ext
  exact undo a w

def start (g : ℕ) : State g := ⟨[],by simp⟩

lemma read (w : List Letter) (hl : w.length ≤ g) (hw : w.IsChain (· ≠ ·)) :
    ((w.map (step g)).prod (start g)).val = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
    change push g a (((w.map (step g)).prod (start g)).val) = a :: w
    rw [ih (by simp at hl; omega) (List.isChain_cons.mp hw).2,pop_push a w hw hl]

def alphabet (g : ℕ) : Alphabet (GroupOf g) g where
  step := step g
  twice := twice
  long w hn hw he := by
    by_contra! h
    have hh := read w h hw
    rw [he,Equiv.Perm.one_apply] at hh
    exact hn hh.symm

end Ball

end FixedHost.Rank.Paired
