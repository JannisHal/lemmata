module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Choose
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
Closure under the factor visits an entire switch when it touches
any of its vertices. In a row it visits at least two active exits,
without any requirement that the whole row belong to one cycle.
-/
structure Visited {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (w : Cube E) (S : Finset (Venue J E)) : Prop where
  moves : ∀ ⦃u v⦄, u ∈ S → F.Move s (F.choose s w) u v → v ∈ S
  even : ∀ j, parity univ (F.reports s w j) = false

namespace Visited
variable {J E X : Type} [DecidableEq E] {F : Frame J E X} {s : Side E → Bool}
    {w : Cube E} {S : Finset (Venue J E)} (h : Visited F s w S)

lemma of_closed {t : Cube J} {hs : F.P.Signals t s} {hw : F.P.RealizesInput t w}
    (hc : (Frame.factor hs hw).Closed S) : Visited F s w S where
  moves _ _ hu ha := hc _ hu _ ((Frame.factor_iff hs hw).mpr ha)
  even j := F.P.even hs hw j

include h

lemma entire {b : Bool} {i : E} {x : Fin 8} (hx : node b i x ∈ S)
    (y : Fin 8) : node b i y ∈ S := by
  refine Pass.connected (w i) (fun u => node b i u ∈ S) ?_ x y hx
  intro u v he hu
  exact h.moves hu ((F.move_node _ _ b i u _).mpr (.inl ⟨v,he,rfl⟩))

lemma endpoint {b : Bool} {i : E} {x : Fin 8} (hx : node b i x ∈ S) (t : Bool) :
    F.target s b (i,t) (w i) ∈ S := by
  have ha : pin b (i,t) (w i) ∈ S := h.entire hx _
  exact h.moves ha (F.out_pin _ _ _ _ _ (decide_eq_true rfl))

lemma other_side {b : Bool} {a : Side E} {k : Bool} (ha : pin b a k ∈ S) :
    pin b (other a) k ∈ S := h.entire ha _

lemma exits {b : Bool} {j : J} {x : Fin 5} (hx : row b j x ∈ S) :
    ∃ a c : Fin 5, a ≠ c ∧ F.ray s b j a ∈ S ∧ F.ray s b j c ∈ S := by
  classical
  let T := univ.filter (fun y => row b j y ∈ S)
  have hc : Pentagon.Linked (F.reports s w j) T := by
    intro u hu v he
    have hu' := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,h.moves hu'
      ((F.move_row _ _ b j u _).mpr (.inl ⟨v,he,rfl⟩))⟩
  have hr (u : Fin 5) (hu : u ∈ T) (he : Pentagon.active (F.reports s w j) u) :
      F.ray s b j u ∈ S := by
    have hu' := (mem_filter.mp hu).2
    exact h.moves hu' ((F.move_row _ _ b j u _).mpr (.inr ⟨(F.active _ _ _ _).trans he,rfl⟩))
  obtain ⟨a,ha,c,hc',hn,he,hf⟩ := Pentagon.exits _ (h.even j) T
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩ hc
  exact ⟨a,c,hn,hr _ ha he,hr _ hc' hf⟩

lemma guard_row {b : Bool} {j : J} (hj : guard b j ∈ S) :
    row b j 2 ∈ S ∧ row b (F.R j) 1 ∈ S := by
  have ha := F.move_guard s (F.choose s w) b j
  exact ⟨h.moves hj ((ha _).mpr (.inl rfl)),h.moves hj ((ha _).mpr (.inr rfl))⟩

end Visited

end FixedHost.Rank.Graphic
