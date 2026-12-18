module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Degree
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Inside a path every vertex reaches the start. In particular any
connected core remains connected. Both ports lie at the endpoints.
-/
variable {V : Type} {G : SimpleGraph V}

lemma propagate {i j : V} (h : G.Reachable i j) {Q : V → Prop}
    (hc : ∀ i j, G.Adj i j → Q i → Q j) (hi : Q i) : Q j := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hi
  | cons h _ ih => exact ih (hc _ _ h hi)

namespace Stretch
variable [DecidableEq V] (P : Stretch V) {b : Bool}

lemma to_start (x : P.City) :
    ∃ p : (P.graph G b).Walk x (P.start x.1), p.length = x.2.val := by
  obtain ⟨i,⟨a,ha⟩⟩ := x
  induction a with
  | zero => exact ⟨.nil,rfl⟩
  | succ a ih =>
    let z : P.City := ⟨i,⟨a,by omega⟩⟩
    obtain ⟨p,hp⟩ := ih (by omega)
    have h : (P.graph G b).Adj (⟨i,⟨a+1,ha⟩⟩ : P.City) z :=
      P.inside ⟨rfl,.inr rfl⟩
    exact ⟨.cons h p,by rw [SimpleGraph.Walk.length_cons,hp]⟩

lemma to_start_reach (x : P.City) :
    (P.graph G b).Reachable x (P.start x.1) :=
  ⟨(P.to_start (G := G) (b := b) x).choose⟩

lemma same_reach {x y : P.City} (he : x.1 = y.1) :
    (P.graph G b).Reachable x y := by
  refine (P.to_start_reach x).trans ?_
  rw [he]
  exact (P.to_start_reach y).symm

lemma reach {i j : V} (h : G.Reachable i j) :
    (P.graph G b).Reachable (P.start i) (P.start j) := by
  refine propagate h (Q := fun j => (P.graph G b).Reachable (P.start i) (P.start j))
    ?_ (SimpleGraph.Reachable.refl _)
  intro x y he hx
  have hh : (P.graph G b).Reachable (P.start x) (P.port x y) := P.same_reach rfl
  exact ((hx.trans hh).trans (P.exterior he).reachable).trans (P.to_start_reach _)

theorem connected (h : G.Connected) : (P.graph G b).Connected := by
  have : Nonempty P.City := h.nonempty.map P.start
  constructor
  intro x y
  exact ((P.to_start_reach x).trans (P.reach (h x.1 y.1))).trans (P.to_start_reach y).symm

lemma from_finish (G : SimpleGraph V) (b : Bool) (i : V) :
    (P.graph G b).dist (P.finish i) (P.start i) ≤ P.gap i := by
  obtain ⟨p,hp⟩ := P.to_start (G := G) (b := b) (P.finish i)
  exact (SimpleGraph.dist_le p).trans hp.le

lemma across_path (G : SimpleGraph V) (b : Bool) (i j k : V) :
    (P.graph G b).dist (P.port i j) (P.port i k) ≤ P.gap i := by
  rw [P.port_eq,P.port_eq]
  split <;> split
  · simp
  · exact P.from_finish _ _ _
  · rw [SimpleGraph.dist_comm]
    exact P.from_finish _ _ _
  · simp

end Stretch

end FixedHost.Rank.Graphic
