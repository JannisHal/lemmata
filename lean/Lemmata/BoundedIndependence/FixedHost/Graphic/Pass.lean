module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Pentagon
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
Choose a spanning path in each switch. Its endpoints are the two
physical terminals of the chosen mode. All edges needed by this
path are among the nine fixed internal edges.
-/
namespace Pass

def remove (t : Bool) (x y : Fin 8) : Bool :=
  if t then decide ((x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
    (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4))
  else decide ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) ∨
    (x = 3 ∧ y = 7) ∨ (x = 7 ∧ y = 3))

def keep (t : Bool) (x y : Fin 8) : Bool := Town.adjacent x y && !remove t x y

lemma sub {t : Bool} {x y : Fin 8} (h : keep t x y) : Town.adjacent x y :=
  (Bool.and_eq_true _ _ |>.mp h).1

lemma comm : ∀ t x y, keep t x y = keep t y x := by decide +kernel
lemma zero : ∀ t x, keep t x x = false := by decide +kernel
lemma degree : ∀ t x,
    (univ.filter fun y => keep t x y).card +
      (terminal x && decide (mode x = t)).toNat = 2 := by decide +kernel

lemma connected (t : Bool) (Q : Fin 8 → Prop)
    (h : ∀ x y, keep t x y → Q x → Q y) (x y : Fin 8) (hx : Q x) : Q y := by
  have he (u v) (hu : keep t u v) : Q u ↔ Q v :=
    ⟨h u v hu,h v u ((comm t v u).trans hu)⟩
  have h₁ := he 0 1 ((by decide : ∀ t, keep t 0 1 = true) t)
  have h₂ := he 1 2 ((by decide : ∀ t, keep t 1 2 = true) t)
  have h₃ := he 3 4 ((by decide : ∀ t, keep t 3 4 = true) t)
  have h₄ := he 5 6 ((by decide : ∀ t, keep t 5 6 = true) t)
  have h₅ := he 6 7 ((by decide : ∀ t, keep t 6 7 = true) t)
  have h₆ : Q 2 ↔ Q 3 := by
    cases t
    · exact he 2 3 (by decide)
    · exact h₂.symm.trans (h₁.symm.trans ((he 0 4 (by decide)).trans h₃.symm))
  have h₇ : Q 4 ↔ Q 5 := by
    cases t
    · exact he 4 5 (by decide)
    · exact h₃.symm.trans ((he 3 7 (by decide)).trans (h₅.symm.trans h₄.symm))
  have hh (i : Fin 8) : Q i ↔ Q 7 := by
    fin_cases i <;> simp [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  exact (hh y).mpr ((hh x).mp hx)

end Pass

end FixedHost.Rank.Graphic
