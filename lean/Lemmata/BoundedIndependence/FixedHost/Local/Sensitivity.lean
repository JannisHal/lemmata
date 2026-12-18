module

public import Lemmata.BoundedIndependence.FixedHost.Local.Read
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Local
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! A pointwise noise budget. It is enough to sum the prices of
the coordinates which can affect each chosen solution. -/

variable {I : Type} [DecidableEq I] [Fintype I] {U : Finset I} {f : Field I}

lemma bit_noise (s : ℝ) (i : I) (x : Cube I) :
    noise s (fun z => bitCost (x i) (z i)) x = (1-s)/2 := by
  have he : (fun z : Cube I => bitCost (x i) (z i)) =
      (fun z => 1/2 - (1/2*sign (x i))*chi {i} z) := by
    funext z
    rw [bit_sign,chi_single]
  simp only [he,noise_sub,noise_const,noise_mul,noise_char,card_singleton,pow_one]
  rw [chi_single]
  linear_combination (-s/2) * sign_mul (x i)

def edits (U : Finset I) (x z : Cube I) : ℝ := ∑ i ∈ U, bitCost (x i) (z i)

omit [Fintype I] [DecidableEq I] in
lemma bit_nn (a b : Bool) : 0 ≤ bitCost a b := by
  unfold bitCost
  split <;> simp

omit [Fintype I] [DecidableEq I] in
lemma edits_nn (U : Finset I) (x z : Cube I) : 0 ≤ edits U x z :=
  sum_nonneg fun _ _ => bit_nn _ _

omit [Fintype I] [DecidableEq I] in
lemma Reads.edits_le (hf : Reads U f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x z, f z ≤ f x + c) (x z : Cube I) :
    f z ≤ f x + c*edits U x z := by
  by_cases he : ∀ i ∈ U, x i = z i
  · rw [hf x z he]
    exact le_add_of_nonneg_right (mul_nonneg hc (edits_nn U x z))
  push Not at he
  obtain ⟨i,hi,he⟩ := he
  have hl : 1 ≤ edits U x z := by
    have hh := single_le_sum (f := fun j => bitCost (x j) (z j))
      (s := U) (fun j _ => bit_nn _ _) hi
    rwa [bitCost,ite_eq_right he] at hh
  exact (h x z).trans (add_le_add_right (le_mul_of_one_le_right hc hl) _)

lemma edits_noise (U : Finset I) (x : Cube I) (s : ℝ) :
    noise s (edits U x) x = U.card * ((1-s)/2) := by
  unfold edits
  rw [noise_sum s U (fun i z => bitCost (x i) (z i))]
  simp only [bit_noise,sum_const,nsmul_eq_mul]

lemma noise_sensitivity {a c : ℝ} (ha : a^2 ≤ 1) (x : Cube I)
    (h : ∀ z, f z ≤ f x + c*edits U x z) :
    noise a f x ≤ f x + c * (U.card * ((1-a)/2)) := by
  refine (noise_mono ha h x).trans ?_
  simp only [noise_add a (fun _ => f x) (fun z => c * edits U x z),
    noise_mul,noise_const,edits_noise,le_refl]

lemma Reads.noise_le (hf : Reads U f) {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (h : ∀ x z, f z ≤ f x + c) (x : Cube I) :
    noise (rho u ^ 2) f x ≤ f x + c * (U.card * u) := by
  have ha : (rho u ^ 2)^2 ≤ 1 := pow_le_one₀ (sq_nonneg _) (rho_sq hu)
  exact (noise_sensitivity ha x (hf.edits_le hc h x)).trans (by
    gcongr
    linarith [rho_upper u])

end FixedHost.Rank.Local
