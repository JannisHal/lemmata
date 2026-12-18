module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.MinimumBound
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Use an absolute rate constant and display the dependence on the
approximation factor. This is a finite estimate, so the factor
can grow with the number of elements.
-/
open Improve
namespace Power
variable {t α κ : ℝ} {N d h m r : ℕ}

lemma speed_bound (ht : 0 < t) (ht' : t ≤ 1) :
    Rank.rate * t^(3/2:ℝ) ≤ speed t := by
  let z := rho (t/16)
  have hz : 0 < z := rho_pos _
  have hz' : z ≤ 1 := rho_le (by positivity)
  have he : z * (t/16+1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/16)) hz.le).trans ?_
    change exp (-(t/16)) * exp (t/16) ≤ 1
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hl : 1/64*t ≤ (1-z)/(1+z) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold Rank.rate speed gain
  rw [div_mul_eq_mul_div,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/64) ht.le]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hl (by norm_num))
    (by linarith [big_pos])

def base (h : ℕ) : ℝ := 1/(8*((h:ℝ)+1))
def coefficient (h : ℕ) (κ : ℝ) : ℝ := Rank.rate * base h^(3/2:ℝ) * κ
def target (c : ℝ) (N : ℕ) (α : ℝ) := exp (c*N/α^(3/2:ℝ))
def prefactor (s : ℕ) (α : ℝ) : ℝ := 432*α*((s:ℝ)+1)^2

lemma base_pos (h : ℕ) : 0 < base h := by unfold base; positivity
lemma coefficient_pos (h : ℕ) (hk : 0 < κ) : 0 < coefficient h κ := by
  have := Rank.rate_pos
  have := base_pos h
  unfold coefficient
  positivity

lemma time (h : ℕ) (ha : 1 ≤ α) : 0 < base h / α ∧ base h / α ≤ 1 ∧
    0 + h*(base h/α) + 1/(8*α) ≤ 1/(4*α) := by
  have hp : 0 < α := by linarith
  unfold base
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ hp,one_mul,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  · field_simp
    linarith

lemma target_le (ha : 1 ≤ α) (hκ : 0 < κ) (hd : κ*N ≤ d) (h : ℕ) :
    target (coefficient h κ) N α ≤ exp (speed (base h/α)*d) := by
  have hp : 0 < α := by linarith
  obtain ⟨ht,ht',_⟩ := time h ha
  have hc := speed_bound ht ht'
  apply Real.exp_le_exp.mpr
  refine le_trans (le_of_eq ?_) (mul_le_mul hc hd (by positivity) (speed_pos ht).le)
  rw [Real.div_rpow (base_pos h).le hp.le,coefficient]
  ring

lemma gap (ha : 1 ≤ α) (hr : 4*r ≤ 3*m) :
    α*(1/(4*α)*m) ≤ (m:ℝ)-r := by
  have hp : 0 < α := by linarith
  have ht : (4:ℝ)*r ≤ 3*m := by exact_mod_cast hr
  rw [show α*(1/(4*α)*m) = m/4 by field_simp]
  linarith

lemma combine {s : ℕ} (ha : 1 ≤ α) (hκ : 0 < κ) (hd : κ*N ≤ d)
    (ht : 1/(8*α)*exp (speed (base h/α)*d) ≤ 54*(s+1:ℝ)^2) :
    target (coefficient h κ) N α ≤ prefactor s α := by
  have hp : 0 < α := by linarith
  refine (target_le ha hκ hd h).trans ?_
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at ht
  exact ht.trans (by unfold prefactor; linarith)

end Power

end FixedHost.Rank.SplitMatroid
