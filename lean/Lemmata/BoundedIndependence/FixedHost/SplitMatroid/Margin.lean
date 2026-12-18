module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Transversal
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
The cost column is normalized symbol distance minus a fixed margin.
A symbol test only reads h bits. At its own input every distance
column vanishes before subtraction of the margin.
-/

open Local
variable {m h d : ℕ} {u δ β : ℝ}

def mismatchAt (y : Cube (Bits m h)) (j : Fin m) (x : Cube (Bits m h)) : ℝ :=
  if block x j = block y j then 0 else 1

def gap (β : ℝ) (y x : Cube (Bits m h)) : ℝ :=
  1 - β - (m:ℝ)⁻¹ * (same x y).card

lemma one_symbol (y : Cube (Bits m h)) (j : Fin m) :
    Budget h 1 (mismatchAt y j) := by
  let S : Finset (Bits m h) := {j} ×ˢ univ
  have hr : Reads S (mismatchAt y j) := by
    intro x z he
    have hh : block x j = block z j := funext fun r => he (j,r) (by simp [S])
    unfold mismatchAt
    rw [hh]
  refine Budget.one hr (by simp [S]) zero_le_one ?_
  intro x z
  unfold mismatchAt
  split_ifs <;> norm_num

lemma symbol_sum (x y : Cube (Bits m h)) :
    ∑ j, mismatchAt y j x = (m:ℝ) - (same x y).card := by
  rw [eq_sub_iff_add_eq,same,card_filter,Nat.cast_sum,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, (1:ℝ) := by
      apply sum_congr rfl
      intro j _
      unfold mismatchAt
      split_ifs <;> simp
    _ = _ := by simp

lemma gap_budget (hm : 0 < m) (β : ℝ) (y : Cube (Bits m h)) :
    Budget h 1 (gap β y) := by
  have ht := Budget.add univ (mismatchAt y) (fun _ => 1) (fun j _ => one_symbol y j)
  have he := ht.unit (a := (m:ℝ)⁻¹) (b := β) (by positivity)
  have hh : (m:ℝ)⁻¹ * m = 1 := inv_mul_cancel₀ (by positivity)
  have hg (x : Cube (Bits m h)) :
      (m:ℝ)⁻¹ * (∑ j, mismatchAt y j x) - β = gap β y x := by
    rw [symbol_sum,mul_sub,hh,gap]
    ring
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hh,hg] using he

def matrix (A : Family m h) (β : ℝ) (x y : Input m) :=
  gap β (high A y) (low A x)

theorem witness (A : Family m h) (hm : 0 < m) (hb : 0 < β)
    (hu : 0 ≤ u) (hd : h ≤ d) (hg : 0 + h*u + δ ≤ β) :
    Witness (low A) (high A) (matrix A β) d u δ := by
  refine witness_of_budget (fun y => gap β (high A y)) (fun y => gap_budget hm _ _)
    hd hu (c := -β) ?_ ?_ ?_
  · intro x y
    unfold gap
    linarith [show 0 ≤ (m:ℝ)⁻¹ * (same (low A x) (high A y)).card by positivity]
  · apply expect_le univ_nonempty
    intro y _
    have he : same (high A y) (high A y) = univ := by ext; simp [same]
    rw [gap,he,card_univ,Fintype.card_fin,inv_mul_cancel₀ (by positivity)]
    linarith
  · linarith

end FixedHost.Rank.SplitMatroid
