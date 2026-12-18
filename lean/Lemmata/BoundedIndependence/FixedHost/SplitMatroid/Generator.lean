module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Small
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Choose a single random binary linear map with two properties. Every
nonzero input has few zero blocks, and every sufficiently small set
of output bits sees a nonzero parity even after fixing one input.
All counts are finite.
-/

abbrev Bits (m h : ℕ) := Fin m × Fin h
abbrev Messages (m : ℕ) := Option (Fin m)
abbrev Family (m h : ℕ) := Table (Bits m h) (Messages m)

variable {m h a k : ℕ}

def tested (m : ℕ) : Finset (Messages m) := univ.image some

@[simp] lemma tested_card (m : ℕ) : (tested m).card = m := by
  rw [tested,card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin]

def short (m h k : ℕ) : Finset (Family m h) :=
  (tests (Bits m h) k).biUnion fun T => avoidCol (tested m) T

lemma short_bound (hh : 0 < h) {s : ℕ} (hm : m = 2*s) (hk : 4*h*k+s+2 ≤ m) :
    (short m h k).card * 4 ≤ Fintype.card (Family m h) := by
  have hc : Fintype.card (Bits m h) = 2*h*s := by
    simp [Bits,hm]
    ring
  have hy := few hh hc hk
  let F := Fintype.card (Family m h)
  have he : (short m h k).card * 2^m ≤ (tests (Bits m h) k).card * F := by
    apply Packing.union_bound
    intro T ht
    have hn := card_pos.mp (mem_filter.mp ht).2.1
    have hx := count_col (tested m) hn.ne_empty
    rw [tested_card] at hx
    exact hx.le
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos m)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right 4 he).trans (by
    rw [mul_right_comm,mul_comm _ F]
    exact Nat.mul_le_mul_left F hy)

def masks (m : ℕ) := (univ : Finset (Messages m)).powerset.filter fun S => 0 < S.card
def blocks (m a : ℕ) := (univ : Finset (Fin m)).powersetCard a

def close (m h a : ℕ) : Finset (Family m h) :=
  (masks m).biUnion fun S => (blocks m a).biUnion fun T =>
    avoid (T ×ˢ univ) S

lemma close_bound (ha : m+1+m+2 ≤ a*h) :
    (close m h a).card * 4 ≤ Fintype.card (Family m h) := by
  let F := Fintype.card (Family m h)
  have hm : (masks m).card ≤ 2^(m+1) := by
    refine le_trans (card_filter_le _ _) ?_
    simp [Messages]
  have hb : (blocks m a).card ≤ 2^m := by
    refine le_trans (card_le_card (t := (univ : Finset (Fin m)).powerset) ?_) (by simp)
    exact fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
  have he : (close m h a).card * 2^(a*h) ≤ (masks m).card * ((blocks m a).card * F) := by
    apply Packing.union_bound
    intro S hs
    apply Packing.union_bound
    intro T ht
    have hs' := card_pos.mp (mem_filter.mp hs).2
    have hx := count (T ×ˢ (univ : Finset (Fin h))) hs'.ne_empty
    rw [card_product,(mem_powersetCard.mp ht).2,card_univ,Fintype.card_fin] at hx
    exact hx.le
  have ht := he.trans (Nat.mul_le_mul hm (Nat.mul_le_mul_right F hb))
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a*h))
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right 4 ht).trans ?_
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) ha
  change _ ≤ F * _
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left F hp)
  rw [pow_add _ (m+1+m),pow_add _ (m+1)]
  ring

end FixedHost.Rank.SplitMatroid
