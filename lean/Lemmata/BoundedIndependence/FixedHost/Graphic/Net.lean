module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Star
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue
namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)

/-!
Exactly two switch midpoints and each guard have degree two.
Every other vertex has degree three, regardless of signals.
-/
lemma net_node (b : Bool) (i : E) (x : Fin 8) (v : Venue J E) :
    (F.net s).Adj (node b i x) v ↔ (∃ y, Town.adjacent x y ∧ v = node b i y) ∨
    (terminal x ∧ v = F.target s b (i,Town.sideOf x) (mode x)) := by
  change F.Move s (full J E) (node b i x) v ↔ _
  rw [move_node]
  simp [full]

lemma net_row (b : Bool) (j : J) (x : Fin 5) (v : Venue J E) :
    (F.net s).Adj (row b j x) v ↔ (∃ y, polygon x y ∧ v = row b j y) ∨
    v = F.ray s b j x := by
  change F.Move s (full J E) (row b j x) v ↔ _
  rw [move_row,exit_full]
  simp [full]

lemma net_guard (b : Bool) (j : J) (v : Venue J E) :
    (F.net s).Adj (guard b j) v ↔ v = row b j 2 ∨ v = row b (F.R j) 1 :=
  F.move_guard s (full J E) b j v

lemma net_pin (b : Bool) (a : Side E) (k : Bool) :
    (F.net s).Adj (pin b a k) (F.target s b a k) := F.out_pin s _ b a k rfl

lemma net_peer (b : Bool) (a : Side E) :
    (F.net s).Adj (pin b a (s a)) (F.peer s b a) := by
  simpa only [target_own] using F.net_pin s b a (s a)

lemma net_contact (b : Bool) (a : Side E) :
    (F.net s).Adj (pin b a (!s a)) (F.contact b a) := by
  simpa only [target_row] using F.net_pin s b a (!s a)

lemma inner_edge (b : Bool) (i : E) {x y : Fin 8} (h : Town.adjacent x y) :
    (F.net s).Adj (node b i x) (node b i y) :=
  (F.net_node s _ _ _ _).mpr (.inl ⟨_,h,rfl⟩)

lemma ring_edge (b : Bool) (j : J) {x y : Fin 5} (h : polygon x y) :
    (F.net s).Adj (row b j x) (row b j y) :=
  (F.net_row s _ _ _ _).mpr (.inl ⟨_,h,rfl⟩)

lemma node_degree (b : Bool) (i : E) (x : Fin 8) :
    DegreeAt (F.net s) (node b i x) (if mid x then 2 else 3) := by
  have hc : ∀ x, (univ.filter fun y => Town.adjacent x y).card + (terminal x).toNat =
      if mid x then 2 else 3 := by decide +kernel
  rw [← hc]
  simpa only [full,Bool.and_true,net] using! ((F.all_ok s).node_star b i x).degree

lemma row_degree (b : Bool) (j : J) (x : Fin 5) :
    DegreeAt (F.net s) (row b j x) 3 := by
  have hc : ∀ x, (univ.filter fun y => polygon x y).card = 2 := by decide +kernel
  have hh := ((F.all_ok s).row_star b j x).degree
  rw [exit_full] at hh
  change DegreeAt _ _ ((univ.filter fun y => polygon x y).card + 1) at hh
  rw [hc] at hh
  exact hh

lemma cap : AtMostThree (F.net s) := by
  have ha : ∀ u, ∃ d, d ≤ 3 ∧ DegreeAt (F.net s) u d := by
    intro u
    refine Venue.cases u (fun u => ∃ d, d ≤ 3 ∧ DegreeAt (F.net s) u d) ?_ ?_ ?_
    · exact fun b i x => ⟨_,by split <;> decide,F.node_degree s b i x⟩
    · exact fun b j x => ⟨_,le_rfl,F.row_degree s b j x⟩
    · exact fun b j => ⟨2,by decide,(F.all_ok s).guard_two b j⟩
  intro u
  obtain ⟨_,hd,U,hu,he⟩ := ha u
  exact ⟨U,hu.le.trans hd,fun _ h => (he _).mp h⟩

end Frame

end FixedHost.Rank.Graphic
