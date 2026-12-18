module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Rank
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Choose the code and the ground size for a fixed alphabet parameter
t. The number of symbols is 2^(4t), constant as the ground grows.
The rank is 128tn and each cap is 64(t+1)n.
-/

def length (t n : ℕ) := 128*t*n
def width (t : ℕ) := 4*t
def limit (t n : ℕ) := 64*(t+1)*n
def overlap (n : ℕ) := 128*n
def stride (t : ℕ) := 128*t*2^width t
def rate (t : ℕ) : ℝ := ((2:ℝ)*stride t)⁻¹
def margin (t : ℕ) : ℝ := 1 / ((t:ℝ)+2)
def ratio (t : ℕ) : ℝ := 2*t / ((t:ℝ)+2)

variable {t n N : ℕ}

lemma dims (ht : 3 ≤ t) (hn : 0 < n) :
    0 < length t n ∧ overlap n + length t n ≤ limit t n + limit t n ∧
    overlap n ≤ limit t n ∧ limit t n < length t n := by
  have hh : 3*n ≤ t*n := Nat.mul_le_mul_right _ ht
  unfold length overlap limit
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  omega

lemma generator (ht : 3 ≤ t) (hn : 0 < n) :
    ∃ A : Family (length t n) (width t), Good A (2*n) (overlap n) := by
  have h : 0 < t*n := by
    have : 0 < t := by omega
    positivity
  apply choose_table (s := 64*(t*n))
  · unfold width; omega
  · unfold length; ring
  · unfold width length
    nlinarith
  · unfold width overlap length
    nlinarith

lemma stride_pos (ht : 3 ≤ t) : 0 < stride t := by
  have : 0 < t := by omega
  unfold stride
  positivity

lemma rate_pos (ht : 3 ≤ t) : 0 < rate t := by
  have := stride_pos ht
  unfold rate
  positivity

lemma sizes (ht : 3 ≤ t) (hN : stride t ≤ N) :
    ∃ n : ℕ, 0 < n ∧ rate t*N ≤ n ∧
      Nonempty (Grid (length t n) (width t) ↪ Fin N) := by
  let n := N/stride t
  have hs := stride_pos ht
  have hn : 0 < n := Nat.div_pos hN hs
  refine ⟨n,hn,?_,?_⟩
  · have hh : N ≤ 2*stride t*n := by
      have h := Nat.div_add_mod N (stride t)
      have hh := Nat.mod_lt N hs
      have he := Nat.le_mul_of_pos_right (stride t) hn
      rw [mul_assoc]
      unfold n at *
      omega
    unfold rate
    rw [inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hh
  · apply Function.Embedding.nonempty_of_card_le
    simp only [Grid,Cube,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    have he : length t n * 2^width t = stride t*n := by unfold length stride; ring
    rw [he]
    exact Nat.mul_div_le N (stride t)

lemma comparison (t n : ℕ) {α : ℝ} (ha : α ≤ ratio t) :
    α * limit t n ≤ (1-margin t)*length t n := by
  refine (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  unfold ratio margin limit length
  push_cast
  field_simp
  ring

lemma near_two {b : ℝ} (hb : b < 2) : ∃ t : ℕ, 3 ≤ t ∧ b ≤ ratio t := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max (3:ℝ) (4/(2-b)))
  obtain ⟨ht,hh⟩ := max_lt_iff.mp ht
  refine ⟨t,by exact_mod_cast ht.le,?_⟩
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by linarith)] at hh
  linarith

end FixedHost.Rank.SplitMatroid
