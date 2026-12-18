module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Certificate
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
External links before and after a contraction. Removing a single
possible neighbor at each marked vertex loses at most twice the
number of marks in the sum of all degrees.
-/
structure Links (V : Type) where
  w : V → V → ℕ
  symm : ∀ i j, w i j = w j i
  zero : ∀ i, w i i = 0
  binary : ∀ i j, w i j ≤ 1

namespace Links
variable {V : Type} (A : Links V)

def weight (S : Finset V) := ∑ x ∈ S, ∑ y ∈ S, A.w x y

lemma even (S : Finset V) : ∃ k, A.weight S = 2*k := by
  classical
  unfold weight
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + ∑ y ∈ S, A.w x y,?_⟩
    rw [sum_insert hx,sum_insert hx,A.zero]
    have he : (∑ y ∈ S, ∑ z ∈ insert x S, A.w y z) =
        (∑ y ∈ S, A.w x y) + 2*k := by
      simp only [sum_insert hx,sum_add_distrib,hk]
      exact congrArg (· + 2*k) (sum_congr rfl fun y _ => A.symm y x)
    rw [he]
    omega

variable [DecidableEq V]

def trim (S : Finset V) (r : V → V) : Links V where
  w i j := if (i ∈ S ∧ j = r i) ∨ (j ∈ S ∧ i = r j) then 0 else A.w i j
  symm i j := by rw [A.symm i j]; simp only [or_comm]
  zero i := by simp [A.zero]
  binary i j := by split; decide; exact A.binary _ _

lemma trim_le (S : Finset V) (r : V → V) (i j : V) :
    (A.trim S r).w i j ≤ A.w i j := by simp only [trim]; split <;> omega

lemma only_one {S : Finset V} {i : V} (hi : i ∈ S) (l r : V → V)
    (h : ∀ j, 0 < A.w i j → j = l i ∨ j = r i) (j : V)
    (hh : 0 < (A.trim S r).w i j) : j = l i := by
  rcases h j (hh.trans_le (A.trim_le _ _ _ _)) with hj|hj
  · exact hj
  · simp [trim,hi,hj] at hh

def pin (S : Finset V) (r : V → V) (i j : V) : ℕ :=
  if i ∈ S ∧ j = r i then 1 else 0

lemma loss_le (S : Finset V) (r : V → V) (i j : V) :
    A.w i j ≤ (A.trim S r).w i j + pin S r i j + pin S r j i := by
  have hh := A.binary i j
  simp only [trim,pin]
  split_ifs <;> first | omega | tauto

variable [Fintype V]

lemma pin_sum (S : Finset V) (r : V → V) :
    (∑ i, ∑ j, pin S r i j) = S.card := by
  simp [pin,ite_and]

lemma total_loss (S : Finset V) (r : V → V) :
    A.weight univ ≤ (A.trim S r).weight univ + 2*S.card := by
  have hh := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) fun j _ => A.loss_le S r i j)
  simp only [sum_add_distrib,pin_sum] at hh
  rw [sum_comm (f := fun i j => pin S r j i),pin_sum] at hh
  simpa only [two_mul,Nat.add_assoc,weight] using hh

end Links

end FixedHost.Rank.Graphic
