module

public import Lemmata.BoundedIndependence.FixedHost.Paths
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The assignment itinerary has no target parameter. Its two portions
    partition the switches and close into a single cyclic list. -/
namespace FixedHost.Blueprint
open Finset City
noncomputable section
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]
    (A : Ordered V J) (p : ℕ) (y : V → Bool)

def active (j : J) := (A.vars j).toList.filter y

def visitRow (j : J) : List (cities A p) :=
  City.guard (some j) :: u j :: (rowPath A p j (active A y j) ++ [out j])

def visitVar (v : V) : List (cities A p) :=
  gate (some v) :: passing A p v y

def rowListAll := (univ : Finset J).toList.flatMap (visitRow A p y)
def varListAll := (univ : Finset V).toList.flatMap (visitVar A p y)

def itinerary : List (cities A p) :=
  rowListAll A p y ++ City.guard none :: (pads A p ++ varListAll A p y)

omit [Fintype V] in
lemma active_len (j : J) :
    (active A y j).length = ∑ i ∈ A.vars j, (y i).toNat := by
  unfold active
  rw [← List.toFinset_card_of_nodup ((nodup_toList _).filter y : (active A y j).Nodup)]
  rw [List.toFinset_filter,toList_toFinset,card_filter]
  exact sum_congr rfl fun i _ => by cases y i <;> decide

omit [Fintype V] in
lemma rowPath_len (j : J) (l : List V) :
    (rowPath A p j l).length = 8*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [rowPath,List.length_append,ih,List.length_cons]
    split <;> simp [cross] <;> omega

omit [Fintype V] in
lemma row_lengths :
    (rowListAll A p y).length = 3*Fintype.card J +
      8*(∑ j, ∑ i ∈ A.vars j, (y i).toNat) := by
  rw [rowListAll,List.length_flatMap,sum_list,mul_sum]
  have h : (∑ _ : J, (3:ℕ)) = 3*Fintype.card J := by simp [Nat.mul_comm]
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  simp [visitRow,rowPath_len,active_len]
  omega

omit [Fintype V] in
lemma passing_len (v : V) :
    (passing A p v y).length =
      ((A.ord v).map fun _ => 8*(!y v).toNat).sum := by
  cases h : y v <;> simp [passing,h,List.length_flatMap,line,List.map_const']

lemma var_lengths :
    (varListAll A p y).length = Fintype.card V +
      8*(∑ j, ∑ i ∈ A.vars j, (!y i).toNat) := by
  rw [varListAll,List.length_flatMap,sum_list]
  have h : (∑ _ : V, (1:ℕ)) = Fintype.card V := by simp
  have he := A.sum_slots (fun _ i => 8*(!y i).toNat)
  simp only [← mul_sum] at he
  rw [← he, ← h, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by simp [visitVar,passing_len,Nat.add_comm]

lemma length (ht : ∀ j, (A.vars j).card = 3) :
    (gate none :: itinerary A p y).length = Fintype.card (cities A p) := by
  have h : (∑ j, ∑ i ∈ A.vars j, (y i).toNat) +
      (∑ j, ∑ i ∈ A.vars j, (!y i).toNat) = 3*Fintype.card J := by
    rw [← sum_add_distrib, Nat.mul_comm, ← card_univ,
      ← sum_const_nat (m := 3) (fun _ _ => rfl)]
    refine sum_congr rfl ?_
    intro j _
    rw [← sum_add_distrib, sum_const_nat (m := 1) (by intro i _; cases y i <;> decide),
      ht]
  rw [List.length_cons,itinerary,List.length_append,List.length_cons,List.length_append,
    row_lengths,var_lengths,pads,List.length_map,length_toList,card_univ,Fintype.card_fin,
    City.size _ _ ht]
  omega

omit [Fintype V] in
lemma line_mem (j : J) (v : V) (k : Fin 8) :
    point A p j v k ∈ line A p j v := by
  apply List.mem_map.mpr
  exact ⟨k,by revert k; decide,rfl⟩

omit [Fintype V] in
lemma cross_mem (j : J) (v : V) (k : Fin 8) :
    point A p j v k ∈ cross A p j v := by
  apply List.mem_map.mpr
  exact ⟨k,by revert k; decide,rfl⟩

omit [Fintype V] in
lemma row_mem (j : J) (l : List V) (v : V) (k : Fin 8) (h : v ∈ l) :
    point A p j v k ∈ rowPath A p j l := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [rowPath]
    rcases List.mem_cons.mp h with rfl|h
    · apply List.mem_append_left
      split
      · exact List.mem_reverse.mpr (cross_mem A p j _ k)
      · exact cross_mem A p j _ k
    · exact List.mem_append_right _ (ih h)

omit [Fintype V] in
lemma from_row (j : J) {x : cities A p} (h : x ∈ visitRow A p y j) :
    x ∈ rowListAll A p y :=
  List.mem_flatMap.mpr ⟨j,by simp,h⟩

lemma from_var (v : V) {x : cities A p} (h : x ∈ visitVar A p y v) :
    x ∈ varListAll A p y :=
  List.mem_flatMap.mpr ⟨v,by simp,h⟩

lemma covers (x : cities A p) : x ∈ gate none :: itinerary A p y := by
  have hrow : ∀ j, ∀ z ∈ visitRow A p y j, z ∈ gate none :: itinerary A p y :=
    fun j _ h => List.mem_cons_of_mem _ (List.mem_append_left _ (from_row A p y j h))
  have hvar : ∀ v, ∀ z ∈ visitVar A p y v, z ∈ gate none :: itinerary A p y :=
    fun v _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (from_var A p y v h))))
  cases x with
  | u j => exact hrow j _ (by simp [visitRow])
  | out j => exact hrow j _ (by simp [visitRow])
  | guard k =>
    cases k with
    | none => simp [itinerary]
    | some j => exact hrow j _ (by simp [visitRow])
  | gate k =>
    cases k with
    | none => simp
    | some v => exact hvar v _ (by simp [visitVar])
  | pad i => simp [itinerary,pads]
  | site j i k =>
    have he : site j i k = point A p j i.val k := by simp [point]
    rw [he]
    cases h : y i.val with
    | false =>
      apply hvar i.val
      rw [visitVar,passing,ite_eq_right (by simp [h])]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨j,(occurs A).mpr i.property,line_mem A p j _ k⟩)
    | true =>
      apply hrow j
      rw [visitRow]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (row_mem A p j _ _ k (List.mem_filter.mpr ⟨mem_toList.mpr i.property,h⟩))))

theorem listing [Nonempty J] (ht : ∀ j, (A.vars j).card = 3) :
    Listing (gate none) (itinerary A p y) := by
  refine ⟨?_,covers A p y,?_⟩
  · have hs : (univ : Finset (cities A p)).toList.Subperm (gate none :: itinerary A p y) :=
      (nodup_toList _).subperm (fun x _ => covers A p y x)
    exact (hs.perm_of_length_le (by rw [length A p y ht,length_toList,card_univ])).nodup
      (nodup_toList _)
  · rw [City.size _ _ ht]
    have := Fintype.card_pos (α := J)
    omega

end
end FixedHost.Blueprint
