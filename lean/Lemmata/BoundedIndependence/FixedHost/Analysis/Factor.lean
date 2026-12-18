module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Iteration
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

lemma partial_heat_eq (a b : ℝ) (U : Finset I) (f : Field I) :
    noise b (partialNoise a U f) = partialNoise (a*b) U f := by
  have he (S : Finset I) :
      (fun x => coeff id f S * (if U ⊆ S then a^(S\U).card * chi (S\U) x else 0)) =
      (fun x => (if U ⊆ S then coeff id f S * a^(S\U).card else 0) * chi (S\U) x) := by
    funext x
    split <;> ring
  funext x
  unfold partialNoise
  rw [noise_sum b univ (fun S y =>
    coeff id f S * (if U ⊆ S then a^(S\U).card * chi (S\U) y else 0))]
  simp only [he,noise_mul,noise_char]
  exact sum_congr rfl fun S _ => by rw [mul_pow]; split <;> ring

namespace Frame

def smoothed (F : Frame I) (t : ℝ) := F.map (heat t)

def preCut (F : Frame I) (t L : ℝ) :=
  F.expand (rho t) fun U => if (U.card : ℝ) ≤ L then √((1-rho (t+t)^2)^U.card) else 0

lemma smooth_preCut (F : Frame I) (t L : ℝ) :
    ((F.preCut t L).smoothed t).mass = (F.cut (rho (t+t)) L).mass := by
  funext x
  let c := fun U : Finset I => if (U.card:ℝ) ≤ L then √((1-rho (t+t)^2)^U.card) else 0
  change (∑ j : F.J × Finset I, (noise (rho t) (fun y =>
    c j.2 * partialNoise (rho t) j.2 (F.val j.1) y) x)^2) =
    ∑ j : F.J × Finset I, (c j.2 * partialNoise (rho (t+t)) j.2 (F.val j.1) x)^2
  simp only [noise_mul,partial_heat_eq,rho_add]

lemma coef_preCut {t : ℝ} (ht : 0 ≤ t) (L : ℝ) (k : ℕ) :
    (if (k:ℝ) ≤ L then √((1-rho (t+t)^2)^k) else 0)^2 ≤ exp L * (1-rho t^2)^k := by
  have hv := sub_nonneg.mpr (rho_sq ht)
  have hw := sub_nonneg.mpr (rho_sq (add_nonneg ht ht))
  split
  next h =>
    rw [Real.sq_sqrt (pow_nonneg hw _)]
    have hh : 1 - rho (t+t)^2 ≤ 2*(1-rho t^2) := by
      rw [rho_add]
      nlinarith [sq_nonneg (1-rho t^2)]
    refine (pow_le_pow_left₀ hw hh k).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hv _)
    have hh' : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) hh' k).trans ?_
    rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
    exact h
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity

lemma mass_preCut (F : Frame I) {t : ℝ} (ht : 0 ≤ t) (L : ℝ) (x : Cube I) :
    (F.preCut t L).mass x ≤ exp L * heat t F.mass x := by
  rw [preCut,mass_expand,heat,← bump_noise]
  simp only [bump,energy_sum,mul_sum]
  refine sum_le_sum fun _ _ => sum_le_sum fun U _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coef_preCut ht L U.card) (sq_nonneg _)

lemma len_preCut (F : Frame I) {t : ℝ} (ht : 0 ≤ t) (L : ℝ) :
    len (F.preCut t L).mass ≤ exp L * len F.mass := by
  refine (len_mono (F.preCut _ _).mass_nn (F.mass_preCut ht L)).trans ?_
  rw [len_mul (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (len_heat ht _) (Real.exp_pos _).le

end Frame

open Split Improve

/-- Scalar smooth factorization in the full relative L² norm. The time
remaining for polynomial approximation is always one sixteenth of u. -/
theorem smooth_factor {u : ℝ} (hu : 0 < u) (j : ℕ)
    (W : Field I) (hw : ∀ x, 0 ≤ W x) :
    ∃ H : Frame I, len H.mass ≤ exp (2*big*span j)*len W ∧
      (∀ x, (H.smoothed (u/16)).mass x ≤ heat u W x) ∧
      len (fun x => heat u W x - (H.smoothed (u/16)).mass x) ≤ exp (-span j) * len W := by
  obtain ⟨V,hv,hm,ht⟩ := finished hu hw j
  let L := 2*big*span j
  let H := V.preCut (u/16) L
  have he : (H.smoothed (u/16)).mass = (V.cut (rho (u/8)) L).mass := by
    rw [show (H.smoothed (u/16)).mass = _ from V.smooth_preCut (u/16) L,
      show u/16+u/16 = u/8 by ring]
  refine ⟨H,(V.len_preCut (by positivity : 0 ≤ u/16) L).trans
    (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le),?_,?_⟩
  · rw [he,← hm]
    exact fun x => V.mass_cut _ _ (rho_sq (by positivity : 0 ≤ u/8)) _
  · rw [he,← hm]
    exact ht

end FixedHost.Rank
