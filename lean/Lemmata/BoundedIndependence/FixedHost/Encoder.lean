module

public import Lemmata.BoundedIndependence.FixedHost.Itinerary
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Exact tour costs, including the two joins between the two backbones. -/
namespace FixedHost
open Finset City
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]

def Ordered.failures (A : Ordered V J) (b : J → Bool) (y : V → Bool) :=
  ∑ j, mismatch (b j) (parity (A.vars j) y)

namespace Blueprint
noncomputable section
variable [Nonempty J] (A : Ordered V J) (p : ℕ) (b : J → Bool) (y : V → Bool)

lemma row_chain (a : Option J) (l : List J) (h : Follows (circle J).next a l) :
    toll (price A p b) (back A p a) (l.flatMap (visitRow A p y)) (City.guard none) =
      (l.map (fun j => mismatch (b j) (parity (A.vars j) y))).sum := by
  induction l generalizing a with
  | nil =>
    have he : (circle J).next a = none := h
    simpa only [he,List.flatMap_nil,toll_nil,List.map_nil,List.sum_nil] using bg A p b a
  | cons j l ih =>
    obtain ⟨he,h'⟩ := h
    have hg := bg A p b a
    rw [he] at hg
    rw [List.flatMap_cons,visitRow,List.cons_append,List.cons_append,List.append_assoc,
      List.singleton_append,toll_cons,hg,Nat.zero_add,toll_cons,gu,Nat.zero_add,toll_join,
      row_cost,active_len,List.map_cons,List.sum_cons]
    exact congrArg (_ + ·) (ih (some j) h')

lemma var_chain (a : Option V) (l : List V) (h : Follows (circle V).next a l) :
    toll (price A p b) (gate ((circle V).next a))
      ((l.flatMap (visitVar A p y)).tail) (gate none) = 0 := by
  induction l generalizing a with
  | nil =>
    have he : (circle V).next a = none := h
    rw [he,List.flatMap_nil,List.tail_nil,toll_nil]
    exact price_zero A p b (at_gate _ _ _ _ _) (at_gate _ _ _ _ _)
  | cons v l ih =>
    obtain ⟨he,h'⟩ := h
    rw [he,List.flatMap_cons,visitVar,List.cons_append,List.tail_cons]
    cases l with
    | nil =>
      have hn : (circle V).next (some v) = none := h'
      rw [List.flatMap_nil,List.append_nil,← hn]
      exact passing_toll A p b v y
    | cons w t =>
      have hv := h'.1
      have hh := ih (some v) h'
      rw [hv,List.flatMap_cons,visitVar,List.cons_append,List.tail_cons] at hh
      rw [List.flatMap_cons,visitVar,List.cons_append,toll_join,hh,Nat.add_zero,← hv]
      exact passing_toll A p b v y

omit [Nonempty J] in
lemma gate_list {a : V} {l : List V} (h : (univ : Finset V).toList = a :: l) :
    varListAll A p y = firstGate A p :: (varListAll A p y).tail := by
  have hf : Follows (circle V).next none (a :: l) := h ▸ (circle V).follows
  rw [varListAll,h,List.flatMap_cons,visitVar,List.cons_append,List.tail_cons,
    firstGate,hf.1]

lemma pads_toll :
    toll (price A p b) (City.guard none) (pads A p) (firstGate A p) = 0 := by
  have he := at_guard A p b none (front A p none) (Or.inr rfl)
  rw [front,pads] at he
  rw [pads]
  have hfree : ∀ (i : Fin p) (l : List (Fin p)),
      toll (price A p b) (pad i) (l.map pad) (firstGate A p) = 0 := by
    intro i l
    induction l generalizing i with
    | nil =>
      rw [List.map_nil,toll_nil]
      exact price_zero A p b (at_pad _ _ _ _ _) (at_gate _ _ _ _ _)
    | cons j l ih =>
      rw [List.map_cons,toll_cons,ih,Nat.add_zero]
      exact price_zero A p b (at_pad _ _ _ _ _) (at_pad _ _ _ _ _)
  cases hp : (univ : Finset (Fin p)).toList with
  | nil =>
    rw [hp] at he
    rw [List.map_nil,toll_nil]
    exact price_zero A p b he (at_gate _ _ _ _ _)
  | cons i l =>
    rw [hp] at he
    rw [List.map_cons,toll_cons,hfree,Nat.add_zero]
    exact price_zero A p b he (at_pad _ _ _ _ _)

lemma itinerary_toll :
    toll (price A p b) (gate none) (itinerary A p y) (gate none) = A.failures b y := by
  have hr := row_chain A p b y none _ (circle J).follows
  rw [sum_list] at hr
  have hv := var_chain A p b y none _ (circle V).follows
  rw [itinerary,toll_join]
  have hh : toll (price A p b) (City.guard none) (pads A p ++ varListAll A p y)
        (gate none) = 0 := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    obtain ⟨v,_⟩ := A.used j
    have hm : v ∈ (univ : Finset V).toList := by simp
    cases h : (univ : Finset V).toList with
    | nil => simp [h] at hm
    | cons a l =>
      rw [gate_list A p y h,toll_join,pads_toll,Nat.zero_add]
      exact hv
  rw [hh,Nat.add_zero]
  exact hr

def tour (ht : ∀ j, (A.vars j).card = 3) : Circuit (cities A p) :=
  (listing A p y ht).circuit

theorem exact_cost (ht : ∀ j, (A.vars j).card = 3) :
    (tour A p y ht).twiceCost (price A p b) =
      2 * (Fintype.card (cities A p) + A.failures b y) := by
  rw [tour,Listing.cost,itinerary_toll]

end
end Blueprint
end FixedHost
