module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Bipartite
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Ordered paths of switches. A head is its own predecessor. All other
switches have one earlier predecessor and at most one later successor.
Store a word by its head bits and the positions of its changes.
-/

structure Order (E : Type) where
  prev : E → E
  depth : E → ℕ
  earlier : ∀ i, prev i ≠ i → depth (prev i) < depth i
  unique : ∀ i j, prev i ≠ i → prev j ≠ j → prev i = prev j → i = j

namespace Order
variable {E : Type} [Fintype E] [DecidableEq E] (O : Order E)

def heads := univ.filter (fun i => O.prev i = i)
def initial (w : Cube E) := O.heads.filter (fun i => w i)
def marks (w : Cube E) := univ.filter (fun i => w i ≠ w (O.prev i))
def later (i : E) := univ.filter (fun j => O.prev j ≠ j ∧ O.prev j = i)

@[simp] lemma mem_heads (i : E) : i ∈ O.heads ↔ O.prev i = i := by simp [heads]

omit [DecidableEq E] in
@[simp] lemma mem_marks (w : Cube E) (i : E) :
    i ∈ O.marks w ↔ w i ≠ w (O.prev i) := by simp [marks]

@[simp] lemma mem_later (i j : E) :
    j ∈ O.later i ↔ O.prev j ≠ j ∧ O.prev j = i := by simp [later]

lemma one_later (i : E) : (O.later i).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨hj,hj'⟩ := (O.mem_later _ _).mp hj
  obtain ⟨hk,hk'⟩ := (O.mem_later _ _).mp hk
  exact O.unique j k hj hk (hj'.trans hk'.symm)

lemma goes_up {i j : E} (h : j ∈ O.later i) : O.depth i < O.depth j := by
  obtain ⟨hj,rfl⟩ := (O.mem_later _ _).mp h
  exact O.earlier _ hj

lemma decode {w v : Cube E} (h : O.initial w = O.initial v)
    (ht : O.marks w = O.marks v) : w = v := by
  have he (n : ℕ) (i : E) (hd : O.depth i < n) : w i = v i := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      by_cases hh : O.prev i = i
      · have hm : i ∈ O.initial w ↔ i ∈ O.initial v := by rw [h]
        exact Bool.eq_iff_iff.mpr (by simpa [initial,hh] using hm)
      · have hp := O.earlier i hh
        have hv := ih (O.prev i) (by omega)
        have hm : i ∈ O.marks w ↔ i ∈ O.marks v := by rw [ht]
        rw [mem_marks,mem_marks,hv] at hm
        cases h1 : w i <;> cases h2 : v i <;> cases h3 : v (O.prev i) <;> simp_all
  exact funext fun i => he (O.depth i + 1) i (Nat.lt_succ_self _)

lemma altered (w : Cube E) (i : E) :
    O.marks (Fourth.flip i w) ⊆ insert i (O.marks w ∪ O.later i) := by
  intro j hj
  rw [mem_marks] at hj
  by_cases he : j = i
  · exact mem_insert.mpr (.inl he)
  by_cases hp : O.prev j = i
  · exact mem_insert.mpr (.inr (mem_union.mpr (.inr ((O.mem_later _ _).mpr
      ⟨fun h => he (h.symm.trans hp),hp⟩))))
  · rw [show Fourth.flip i w j = w j from ite_eq_right he,
      show Fourth.flip i w (O.prev j) = w (O.prev j) from ite_eq_right hp] at hj
    exact mem_insert.mpr (.inr (mem_union.mpr (.inl ((O.mem_marks _ _).mpr hj))))

lemma increase (w : Cube E) (i : E) :
    (O.marks (Fourth.flip i w)).card ≤ (O.marks w).card + 2 := by
  have h := (card_le_card (O.altered w i)).trans (card_insert_le _ _)
  have := card_union_le (O.marks w) (O.later i)
  have := O.one_later i
  omega

end Order

namespace Order
variable {E : Type} [Fintype E] [DecidableEq E] (O : Order E)

lemma incoming {w : Cube E} {i : E} (h : i ∈ O.marks w) :
    (O.marks (Fourth.flip i w)).card ≤ (O.marks w).card ∧
    ((O.marks (Fourth.flip i w)).card = (O.marks w).card →
      (∑ j ∈ O.marks w, O.depth j) <
        ∑ j ∈ O.marks (Fourth.flip i w), O.depth j) := by
  have he := (O.mem_marks _ _).mp h
  have hn : O.prev i ≠ i := fun hi => he (congrArg w hi.symm)
  have hc : i ∉ O.marks (Fourth.flip i w) := by
    simp only [mem_marks,not_not,Fourth.flip,ite_true,ite_eq_right hn]
    cases hw : w i <;> cases hw' : w (O.prev i) <;> simp_all
  have hs : O.marks (Fourth.flip i w) ⊆ (O.marks w).erase i ∪ O.later i := by
    intro j hj
    have hu := O.altered w i hj
    have hji := ne_of_mem_of_not_mem hj hc
    rcases mem_insert.mp hu with hm|hm
    · contradiction
    rcases mem_union.mp hm with hm|hm
    · exact mem_union_left _ (mem_erase.mpr ⟨hji,hm⟩)
    · exact mem_union_right _ hm
  have h1 := card_le_card hs
  have h2 := card_union_le ((O.marks w).erase i) (O.later i)
  have h3 := card_erase_add_one h
  have h4 := O.one_later i
  refine ⟨by omega,?_⟩
  intro heq
  have hs' := eq_of_subset_of_card_le hs (by omega)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (O.later i).card = 1 by omega)
  have ht := O.goes_up (show j ∈ O.later i by simp [hj])
  rw [hs',hj,union_comm,singleton_union]
  have hj' : j ∉ (O.marks w).erase i := by
    rw [hj,union_comm,singleton_union] at h1
    intro hh
    rw [insert_eq_of_mem hh] at h1
    omega
  rw [sum_insert hj',← add_sum_erase _ O.depth h]
  omega

end Order

end FixedHost.Rank.Paired
