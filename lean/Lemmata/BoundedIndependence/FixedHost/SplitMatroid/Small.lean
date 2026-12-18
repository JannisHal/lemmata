module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Rectangle
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Weighted counting for the small subsets of the output coordinates.
The slack of two bits reserves three quarters of the probability
space before we impose the distance requirement.
-/
variable {I : Type} [Fintype I] {h k m b s : ℕ}

def tests (I : Type) [Fintype I] (k : ℕ) :=
  (univ : Finset I).powerset.filter fun S => 0 < S.card ∧ S.card ≤ k

lemma ball (I : Type) [Fintype I] (k : ℕ) (hb : 0 < b) :
    ((tests I k).card : ℝ) ≤ (b:ℝ)^k * (1+(b:ℝ)⁻¹)^Fintype.card I := by
  let z := (b:ℝ)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hb)
  have he : (1+z)^Fintype.card I = ∑ T ∈ (univ : Finset I).powerset, z^T.card := by
    rw [Paired.subset_weight,card_univ]
  have hc : ((tests I k).card:ℝ)*z^k ≤ (1+z)^Fintype.card I := by
    rw [he,← nsmul_eq_mul,← sum_const]
    have hsub : tests I k ⊆ (univ : Finset I).powerset := filter_subset _ _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (by
      intros; positivity))
    apply sum_le_sum
    intro T hT
    exact pow_le_pow_of_le_one hz.le hz' (mem_filter.mp hT).2.2
  unfold z at hc
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm] at hc
  exact hc

lemma radius (hh : 0 < h) : (1+((4*h:ℕ):ℝ)⁻¹)^(2*h) ≤ 2 := by
  have hs : exp (1/2) < 2 := by
    have he : exp (1/2) * exp (1/2) < 4 := by
      rw [← Real.exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (show 1+((4*h:ℕ):ℝ)⁻¹ ≤ exp (((4*h:ℕ):ℝ)⁻¹) from
      by rw [add_comm]; exact Real.add_one_le_exp _) _) ?_
  rw [← Real.exp_nat_mul]
  have he : ((2*h:ℕ):ℝ)*((4*h:ℕ):ℝ)⁻¹ = 1/2 := by
    push_cast
    field_simp
    ring
  rw [he]
  exact hs.le

lemma few (hh : 0 < h) (hI : Fintype.card I = 2*h*s) (hm : 4*h*k+s+2 ≤ m) :
    (tests I k).card * 4 ≤ 2^m := by
  have he : ((tests I k).card:ℝ) ≤ 2^(4*h*k+s) := by
    refine (ball I k (b := 4*h) (by positivity)).trans ?_
    rw [hI,pow_mul (1+((4*h:ℕ):ℝ)⁻¹),pow_add,pow_mul (2:ℝ) (4*h)]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (Nat.lt_two_pow_self (n := 4*h)).le) _
    · exact pow_le_pow_left₀ (by positivity) (radius hh) _
  have hn : (tests I k).card ≤ 2^(4*h*k+s) := by exact_mod_cast he
  refine (Nat.mul_le_mul_right _ hn).trans ?_
  rw [show (4:ℕ) = 2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hm

end FixedHost.Rank.SplitMatroid
