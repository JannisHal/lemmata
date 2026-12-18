module

public import Lemmata.BoundedIndependence.FixedHost.Blueprint
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! No row vertex or charged guard is counted twice. The distinguished
    guard after the last row connects to the padding or the variable gates. -/
namespace FixedHost
open Finset City
variable {I X : Type}

lemma nodup_flat (s : Finset I) (f : I → List X)
    (h : ∀ i ∈ s, (f i).Nodup)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ f i, x ∉ f j) :
    (s.toList.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i hi => h i (mem_toList.mp hi),?_⟩
  apply s.nodup_toList.imp_of_mem
  intro i j hi hj hij
  exact List.disjoint_left.mpr fun x hx => hd i (mem_toList.mp hi) j (mem_toList.mp hj) hij x hx

namespace Blueprint
noncomputable section
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]
    (A : Ordered V J) (p : ℕ)

def pads : List (cities A p) := (univ : Finset (Fin p)).toList.map pad
def firstGate : cities A p := gate ((circle V).next none)
def back : Option J → cities A p
  | none => gate none
  | some i => out i
def front : Option J → cities A p
  | none => (pads A p).headD (firstGate A p)
  | some i => u i

def guards : Finset (cities A p) :=
  (univ : Finset (Option J)).image guard

def neighbors : cities A p → Finset (cities A p)
  | City.guard i => {back A p ((circle J).next.symm i), front A p i}
  | _ => ∅

omit [Fintype V] in
lemma guard_iff (x : cities A p) : x ∈ guards A p ↔ ∃ k, guard k = x := by
  simp [guards]

lemma nonempty_prev [Nonempty I] [Fintype I] [DecidableEq I] :
    (circle I).next.symm none ≠ none := by
  intro he
  have hh : (circle I).next none = none :=
    (congrArg (circle I).next he).symm.trans ((circle I).next.apply_symm_apply _)
  have hc := (circle I).follows
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have hi : i ∈ (univ : Finset I).toList := by simp
  cases h : (univ : Finset I).toList with
  | nil => simp [h] at hi
  | cons j l =>
    have he : Follows (circle I).next none (j :: l) := h ▸ hc
    simp [Follows,hh] at he

lemma degree [Nonempty J] (x : cities A p) (hx : x ∈ guards A p) :
    (neighbors A p x).card = 2 := by
  obtain ⟨k,rfl⟩ := (guard_iff A p _).mp hx
  rw [neighbors]
  apply card_pair
  cases k with
  | some j => cases (circle J).next.symm (some j) <;> simp [back,front]
  | none =>
    cases h : (circle J).next.symm none with
    | none => exact (nonempty_prev h).elim
    | some j =>
      unfold front pads
      cases (univ : Finset (Fin p)).toList <;> simp [List.headD,firstGate,back]

lemma ports (j : J) : (shape A p j).ports.map Prod.swap =
    [(guard (some j),u j),(guard ((circle J).next (some j)),out j)] := by
  simp [RowShape.ports,shape]

lemma port_list :
    ((univ : Finset J).toList.flatMap (fun j => (shape A p j).ports.map Prod.swap)).Subperm
      ((guards A p).toList.flatMap fun x => (neighbors A p x).toList.map (fun y => (x,y))) := by
  apply List.Nodup.subperm
  · apply nodup_flat
    · intro i _
      simp [ports]
    · intro i _ j _ hij x hx
      simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at *
      rcases hx with rfl|rfl <;> simp [hij]
  · intro xy hm
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
    simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · apply List.mem_flatMap.mpr
      refine ⟨guard (some j),by simp [guard_iff],?_⟩
      simp [neighbors,front]
    · apply List.mem_flatMap.mpr
      refine ⟨guard ((circle J).next (some j)),by simp [guard_iff],?_⟩
      simp [neighbors,back]

lemma rowList (j : J) : (shape A p j).cities =
    [u j,out j] ++ (A.vars j).toList.flatMap
      (fun i => (univ : Finset (Fin 8)).toList.map (point A p j i)) := rfl

lemma mem_rowList (j : J) (x : cities A p) :
    x ∈ (shape A p j).cities ↔ x = u j ∨ x = out j ∨
      ∃ (i : ↥(A.vars j)) (k : Fin 8), site j i k = x := by
  simp only [rowList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap,List.mem_map,mem_toList,mem_univ,true_and,or_assoc]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨v,_,k,he⟩
    exact ⟨_,k,he⟩
  · rintro ⟨v,k,rfl⟩
    exact ⟨v.val,v.property,k,by simp [point]⟩

lemma one_row (j : J) : (shape A p j).cities.Nodup := by
  rw [rowList]
  apply List.nodup_append.mpr
  refine ⟨by simp,?_,?_⟩
  · apply nodup_flat
    · intro i _
      apply List.Nodup.map _ (nodup_toList _)
      intro k k' he
      simpa [point] using he
    · intro i hi i' hi' hne x hx hm
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨k',_,he⟩ := List.mem_map.mp hm
      have hh : index A j i' = index A j i := (by simpa [point] using he : index A j i' =
        index A j i ∧ k' = k).1
      exact hne ((index_val A hi).symm.trans ((congrArg Subtype.val hh.symm).trans (index_val A hi')))
  · intro x hx y hy
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [point]

lemma separate :
    (((univ : Finset J).toList.flatMap (fun j => (shape A p j).cities)) ++
      (guards A p).toList).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,nodup_toList _,?_⟩
  · apply nodup_flat _ _ (fun j _ => one_row A p j)
    intro i _ j _ hij x hx
    rw [mem_rowList] at hx ⊢
    rcases hx with rfl|rfl|⟨a,k,rfl⟩ <;> simp [hij,Ne.symm hij]
  · intro x hx y hy
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨k,rfl⟩ := (guard_iff A p _).mp (mem_toList.mp hy)
    rw [mem_rowList] at hj
    rcases hj with rfl|rfl|⟨v,a,rfl⟩ <;> simp

def strips [Nonempty J] : Strips A (cities A p) where
  shape := shape A p
  linked := linked A p
  slots _ := by simp [shape]
  guards := guards A p
  neighbors := neighbors A p
  guardDegree := degree A p
  guardPorts := port_list A p
  separate := separate A p

end
end Blueprint
end FixedHost
