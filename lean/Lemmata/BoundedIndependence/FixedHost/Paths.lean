module

public import Lemmata.BoundedIndependence.FixedHost.LocalCost
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! A row path alternates orientations starting from the last switch.
    Its total toll is paid at its first edge. The main paths have zero toll. -/
namespace FixedHost.Blueprint
open Finset City
noncomputable section
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J] [Nonempty J]
    (A : Ordered V J) (p : ℕ) (b : J → Bool)

def line (j : J) (i : V) : List (cities A p) :=
  [0,1,2,3,4,5,6,7].map (point A p j i)

def cross (j : J) (i : V) : List (cities A p) :=
  [2,1,0,4,3,7,6,5].map (point A p j i)

def rowPath (j : J) : List V → List (cities A p)
  | [] => []
  | i :: l =>
    (if l.length % 2 = 0 then (cross A p j i).reverse else cross A p j i) ++ rowPath j l

def landing (j : J) : List V → cities A p
  | [] => out j
  | i :: l => point A p j i (if l.length % 2 = 0 then 5 else 2)

lemma line_toll (j : J) (i : V) (x y : cities A p) (l : List (cities A p)) :
    toll (price A p b) x (line A p j i ++ l) y =
      (price A p b).extra x (point A p j i 0) +
      toll (price A p b) (point A p j i 7) l y := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_,_⟩ := internal A p b j i
  simp [line,toll_cons,h0,h1,h2,h3,h4,h5,h6]

lemma cross_toll (j : J) (i : V) (x y : cities A p) (l : List (cities A p)) :
    toll (price A p b) x (cross A p j i ++ l) y =
      (price A p b).extra x (point A p j i 2) +
      toll (price A p b) (point A p j i 5) l y := by
  obtain ⟨h0,h1,_,h3,_,h5,h6,h7,h8⟩ := internal A p b j i
  rw [reverse A p b] at h0 h1 h3 h5 h6
  simp [cross,toll_cons,h0,h1,h3,h5,h6,h7,h8]

lemma reverse_toll (j : J) (i : V) (x y : cities A p) (l : List (cities A p)) :
    toll (price A p b) x ((cross A p j i).reverse ++ l) y =
      (price A p b).extra x (point A p j i 5) +
      toll (price A p b) (point A p j i 2) l y := by
  obtain ⟨h0,h1,_,h3,_,h5,h6,h7,h8⟩ := internal A p b j i
  rw [reverse A p b] at h7 h8
  simp [cross,toll_cons,h0,h1,h3,h5,h6,h7,h8]

lemma row_toll (j : J) (x : cities A p) (l : List V) :
    toll (price A p b) x (rowPath A p j l) (out j) =
      (price A p b).extra x (landing A p j l) := by
  induction l generalizing x with
  | nil => exact toll_nil _ _ _
  | cons i l ih =>
    rw [rowPath,landing]
    by_cases h : l.length % 2 = 0
    · rw [ite_eq_left h,ite_eq_left h,reverse_toll,ih]
      cases l with
      | nil => simp [landing,co]
      | cons a t =>
        rw [List.length_cons] at h
        rw [landing,ite_eq_right (by omega : ¬ t.length % 2 = 0),cc,Nat.add_zero]
    · rw [ite_eq_right h,ite_eq_right h,cross_toll,ih]
      cases l with
      | nil => simp at h
      | cons a t =>
        rw [List.length_cons] at h
        rw [landing,ite_eq_left (by omega : t.length % 2 = 0),dd,Nat.add_zero]

lemma row_cost (j : J) (l : List V) :
    toll (price A p b) (u j) (rowPath A p j l) (out j) =
      mismatch (b j) (decide (l.length % 2 = 1)) := by
  rw [row_toll]
  cases l with
  | nil => exact uo A p b j
  | cons i l =>
    rw [landing,List.length_cons]
    by_cases h : l.length % 2 = 0
    · rw [ite_eq_left h,ud,decide_eq_true (by omega)]
    · rw [ite_eq_right h,uc,decide_eq_false (by omega)]

lemma main_toll (v : V) (a : Option J) (l : List J)
    (ha : ∀ i, a = some i → v ∈ A.vars i)
    (hs : ∀ j ∈ l, v ∈ A.vars j) (hf : Follows (wire A v).next a l) :
    toll (price A p b) (startAt A p v a)
      (l.flatMap (fun j => line A p j v)) (endAt A p v none) = 0 := by
  induction l generalizing a with
  | nil =>
    rw [List.flatMap_nil,toll_nil]
    exact route_link A p b v _ _ hf ha (by simp)
  | cons j l ih =>
    obtain ⟨he,hf'⟩ := hf
    have hj : ∀ i : J, some j = some i → v ∈ A.vars i := by
      intro i hi
      cases hi
      exact hs j List.mem_cons_self
    rw [List.flatMap_cons, line_toll]
    have h := route_link A p b v a (some j) he ha hj
    exact (congrArg₂ Nat.add h (ih (some j) hj
      (fun i hi => hs i (List.mem_cons_of_mem j hi)) hf')).trans (by decide)

def passing (v : V) (y : V → Bool) : List (cities A p) :=
  if y v then [] else (A.ord v).flatMap (fun j => line A p j v)

lemma passing_toll (v : V) (y : V → Bool) :
    toll (price A p b) (gate (some v)) (passing A p v y)
      (gate ((circle V).next (some v))) = 0 := by
  unfold passing
  split
  · rw [toll_nil]
    exact price_zero A p b (at_gate _ _ _ _ _) (at_gate _ _ _ _ _)
  · exact main_toll A p b v none _ (by simp) (fun _ h => (occurs A).mp h) (wire A v).follows

end
end FixedHost.Blueprint
