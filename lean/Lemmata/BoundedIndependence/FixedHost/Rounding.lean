module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Conditional rounding for parity equations of bounded occurrence. -/
namespace FixedHost
open Finset

variable {V J : Type} [DecidableEq V] [Fintype J]

/-- Variables are stored without repetition in each equation. -/
structure Host (V J : Type) [DecidableEq V] [Fintype J] where
  vars : J → Finset V
  owner : J → V
  incident : ∀ j, owner j ∈ vars j
  degree : ∀ v, (univ.filter fun j => v ∈ vars j).card ≤ 7

namespace Host

def parity (A : Host V J) (x : V → Bool) (j : J) : ℕ :=
  (∑ v ∈ A.vars j, (x v).toNat) % 2

def wrong (A : Host V J) (b : J → Bool) (x : V → Bool) (j : J) : ℕ :=
  if A.parity x j = (b j).toNat then 0 else 1

/-- Count only equations with no unset variables. -/
def closedLoss (A : Host V J) (b : J → Bool) (s : Finset V) (x : V → Bool) : ℕ :=
  ∑ j, if Disjoint (A.vars j) s then A.wrong b x j else 0

def loss (A : Host V J) (b : J → Bool) (x : V → Bool) : ℕ :=
  ∑ j, A.wrong b x j

def flip (x : V → Bool) (v i : V) : Bool := if i = v then !(x i) else x i

variable (A : Host V J) (b : J → Bool)

lemma wrong_flip_mem (x : V → Bool) (v : V) (j : J) (hv : v ∈ A.vars j) :
    A.wrong b x j + A.wrong b (flip x v) j = 1 := by
  have he : (∑ i ∈ (A.vars j).erase v, (flip x v i).toNat) =
      ∑ i ∈ (A.vars j).erase v, (x i).toNat := by
    refine sum_congr rfl ?_
    intro i hi
    simp [flip, (mem_erase.mp hi).1]
  unfold wrong parity
  rw [← add_sum_erase _ (fun i => (x i).toNat) hv,
      ← add_sum_erase _ (fun i => (flip x v i).toNat) hv, he]
  simp only [flip, ite_true]
  cases hx : x v <;> cases hb : b j <;> simp only [Bool.not_true, Bool.not_false,
    Bool.toNat_true, Bool.toNat_false] <;> split_ifs <;> omega

lemma wrong_flip_not_mem (x : V → Bool) (v : V) (j : J) (hv : v ∉ A.vars j) :
    A.wrong b (flip x v) j = A.wrong b x j := by
  have he : A.parity (flip x v) j = A.parity x j := by
    unfold parity
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    have hne : i ≠ v := by rintro rfl; exact hv hi
    simp [flip, hne]
  simp [wrong, he]

lemma both_choices (v : V) (s : Finset V) (x : V → Bool) :
    A.closedLoss b s x + A.closedLoss b s (flip x v) ≤
      2 * A.closedLoss b (insert v s) x + 7 := by
  have hd : (∑ j : J, if v ∈ A.vars j then (1:ℕ) else 0) ≤ 7 := by
    rw [← sum_filter, ← card_eq_sum_ones]
    exact A.degree v
  refine le_trans ?_ (Nat.add_le_add_left hd _)
  unfold closedLoss
  rw [← sum_add_distrib, two_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro j _
  simp only [disjoint_insert_right]
  by_cases hv : v ∈ A.vars j
  · have h := A.wrong_flip_mem b x v j hv
    by_cases hdis : Disjoint (A.vars j) s <;> simp [hv, hdis, h]
  · have h := A.wrong_flip_not_mem b x v j hv
    simp [hv, h]

/-- One step chooses the better value for the last unset bit of each new row. -/
theorem round (s : Finset V) (x : V → Bool) :
    ∃ y, A.loss b y ≤ A.closedLoss b s x + 3 * s.card := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x, by simp [loss, closedLoss]⟩
  | @insert v s hv ih =>
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := ih (flip x v)
    have h := A.both_choices b v s x
    rw [card_insert_of_notMem hv]
    by_cases h' : A.loss b y ≤ A.loss b z
    · exact ⟨y, by omega⟩
    · exact ⟨z, by omega⟩

end Host
end FixedHost
