module

public import Lemmata.BoundedIndependence.LPPCP.Blocks

/-! The exact finite-difference product rule and resolvent recursion. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {m : ℕ}

def toggle (S : Mask m) (x : Cube m) : Cube m := fun i => if i ∈ S then !(x i) else x i
@[simp] lemma toggle_empty (x : Cube m) : toggle ∅ x = x := by ext; simp [toggle]
lemma toggle_insert {i : Fin m} {S : Mask m} (hi : i ∉ S) (x : Cube m) :
    toggle (insert i S) x = flip i (toggle S x) := by
  ext j; by_cases h : j = i <;> simp [toggle, flip, h, hi]
lemma toggle_flip (S : Mask m) (i : Fin m) (x : Cube m) :
    toggle S (flip i x) = flip i (toggle S x) := by
  ext j; by_cases h : j = i <;> by_cases hj : i ∈ S <;> simp [toggle, flip, h, hj]

lemma diff_sub (S : Mask m) (f g : Cube m → ℝ) (x : Cube m) :
    diff S (fun y => f y - g y) x = diff S f x - diff S g x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert _ _ _ ih => simp only [diff_insert, ih]; ring

lemma diff_scale (S : Mask m) (c : ℝ) (f : Cube m → ℝ) (x : Cube m) :
    diff S (fun y => c * f y) x = c * diff S f x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert _ _ _ ih => simp only [diff_insert, ih]; ring

lemma diff_const (S : Mask m) (c : ℝ) (x : Cube m) :
    diff S (fun _ => c) x = if S = ∅ then c else 0 := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert _ _ _ ih => rw [diff_insert, ih, ih]; simp

lemma diff_mul (S : Mask m) (f g : Cube m → ℝ) (x : Cube m) :
    diff S (fun y => f y * g y) x =
      ∑ B ∈ S.powerset, diff B f x * diff (S \ B) g (toggle B x) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i S hi ih =>
    rw [diff_insert, ih, ih, ← sum_sub_distrib, sum_div, sum_powerset_insert hi, ← sum_add_distrib]
    apply sum_congr rfl; intro B hB
    have hb : i ∉ B := fun h => hi (mem_powerset.mp hB h)
    have he : insert i S \ B = insert i (S \ B) := by
      ext j; by_cases h : j = i <;> simp [h, hb]
    have he' : insert i S \ insert i B = S \ B := by
      ext j; by_cases h : j = i <;> simp [h, hi]
    rw [he, he', diff_insert, diff_insert, toggle_insert hb, toggle_flip]; ring

def resolvent (s : ℝ) (u : Cube m → ℝ) (x : Cube m) := s^2 / (s^2 + u x)

/-- The state for a later block is evaluated after toggling the earlier block. -/
lemma resolvent_rec {s : ℝ} (hs : 0 < s) {u : Cube m → ℝ} (hu : ∀ x, 0 ≤ u x)
    {S : Mask m} (hS : S ≠ ∅) (x : Cube m) :
    -(s^2+u x) * diff S (resolvent s u) x =
      ∑ B ∈ S.powerset.erase ∅, diff B u x * diff (S \ B) (resolvent s u) (toggle B x) := by
  have he : (fun y => u y * resolvent s u y) = fun y => s^2 - s^2 * resolvent s u y := by
    funext y; unfold resolvent
    have h : 0 < s^2 + u y := add_pos_of_pos_of_nonneg (by positivity) (hu y)
    field_simp; ring
  have h := diff_mul S u (resolvent s u) x
  rw [he, diff_sub, diff_const, ite_eq_right hS, diff_scale,
    ← add_sum_erase _ _ (show (∅ : Mask m) ∈ S.powerset by simp)] at h
  simp only [diff_empty, sdiff_empty, toggle_empty] at h
  linarith

lemma subset_weight {S : Mask m} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : S.card * p ≤ 1/2) :
    ∑ B ∈ S.powerset.erase ∅, p^B.card ≤ 1 := by
  have h : ∑ B ∈ S.powerset, p^B.card = (1+p)^S.card := by
    simpa using (prod_one_add (f := fun _ => p) S).symm
  have h₁ : 1/2 ≤ (1-p)^S.card := by
    have he := one_add_mul_le_pow (show -2 ≤ -p by linarith) S.card
    rw [← sub_eq_add_neg] at he; linarith
  have h₂ : (1+p)^S.card * (1-p)^S.card ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ (mul_nonneg (by linarith) (by linarith)); nlinarith
  rw [← add_sum_erase _ _ (show (∅ : Mask m) ∈ S.powerset by simp), card_empty, pow_zero] at h
  nlinarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1+p)^S.card)]

/-- Weighted Cauchy--Schwarz, charging `p⁻¹` per coordinate of the next block. -/
lemma subset_cs {S : Mask m} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hs : S.card * p ≤ 1/2)
    (f : Mask m → ℝ) :
    (∑ B ∈ S.powerset.erase ∅, f B)^2 ≤ ∑ B ∈ S.powerset.erase ∅, (p⁻¹)^B.card * f B ^ 2 := by
  have h := weighted_cs (S.powerset.erase ∅) (fun B => p^B.card) (fun _ => 1)
    (fun B => (p⁻¹)^B.card * f B) (fun _ _ => by positivity)
  simp only [one_mul, one_pow, mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne'] at h
  have he (B : Mask m) : p^B.card * ((p⁻¹)^B.card * f B)^2 = (p⁻¹)^B.card * f B^2 := by
    rw [mul_pow, pow_two ((p⁻¹)^B.card), ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne',
      one_pow, one_mul]
  simp_rw [he] at h
  exact h.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => by positivity)
    (subset_weight hp.le hp' hs))
end LPPCP
