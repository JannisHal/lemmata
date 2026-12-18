module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Possibilities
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
Read only one signal at a vertex. In the case of a private
wire, the receiver's role follows from the sender's.
-/
open Local
variable {F} {k : ℕ} {σ : Cube J → Side E → Bool}
    (hs : ∀ z, F.P.Signals z (σ z))
    (hr : ∀ a, ∃ U : Finset J, U.card ≤ k ∧ Reads U (fun x => σ x a))

include hs hr in
lemma local_edge (u : Venue J E) :
    ∃ U : Finset J, U.card ≤ k ∧ ∀ v, Reads U (fun x => (F.net (σ x)).Adj u v) := by
  obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
  · obtain ⟨U,hu,h⟩ := hr (i,Town.sideOf x)
    refine ⟨U,hu,?_⟩
    intro v r t he
    change (F.net (σ r)).Adj (node b i x) v = (F.net (σ t)).Adj (node b i x) v
    rw [F.net_node (σ r) b i x v,F.net_node (σ t) b i x v,choices (hs r),choices (hs t)]
    rw [show σ r (i,Town.sideOf x) = σ t (i,Town.sideOf x) from h r t he]
  · obtain ⟨U,hu,h⟩ := hr (F.P.atRow j (color y))
    refine ⟨U,hu,?_⟩
    intro v r t he
    change (F.net (σ r)).Adj (row b j y) v = (F.net (σ t)).Adj (row b j y) v
    rw [F.net_row (σ r) b j y v,F.net_row (σ t) b j y v]
    simp only [ray,h r t he]
  · refine ⟨∅,by simp,?_⟩
    intro v r t _
    change (F.net (σ r)).Adj (Venue.guard b j) v = (F.net (σ t)).Adj (Venue.guard b j) v
    rw [F.net_guard (σ r) b j v,F.net_guard (σ t) b j v]

def scope : Scope (fun z => F.net (σ z)) 4 k where
  near u := (four_any hs u).choose
  bits u _ := (local_edge hs hr u).choose
  degree u := (four_any hs u).choose_spec.1
  width u _ := (local_edge hs hr u).choose_spec.1
  covers {x u v} := (four_any hs u).choose_spec.2 x v
  reads u v := (local_edge hs hr u).choose_spec.2 v

end Frame

end FixedHost.Rank.Graphic
