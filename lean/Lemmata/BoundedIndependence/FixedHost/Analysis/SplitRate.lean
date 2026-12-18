module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Variance
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

namespace Split

def dec (i : ℕ) := (7/8:ℝ)^i
def span (i : ℕ) := (2:ℝ)^i
def limit (i : ℕ) := 65536 * span i * (1-dec i)
def loss (i : ℕ) := (1/4:ℝ)^i / 256
def spent (i : ℕ) := (1 - (1/2:ℝ)^i) / 16

lemma dec_pos (i) : 0 < dec i := by unfold dec; positivity
lemma dec_le (i) : dec i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma span_pos (i) : 0 < span i := by unfold span; positivity
lemma span_step (i) : span (i+1) = span i * 2 := pow_succ _ _
lemma span_mono {i j : ℕ} (h : i ≤ j) : span i ≤ span j :=
  pow_le_pow_right₀ (by norm_num) h
lemma span_min (i) : 1 ≤ span i := one_le_pow₀ (by norm_num)
lemma limit_le (i) : limit i ≤ 65536 * span i :=
  mul_le_of_le_one_right (mul_nonneg (by norm_num) (span_pos _).le) (by linarith [dec_pos i])
lemma loss_pos (i) : 0 < loss i := by unfold loss; positivity

lemma spent_le (i) : spent i ≤ 1/16 := by
  unfold spent
  linarith [show 0 ≤ (1/2:ℝ)^i by positivity]

lemma spend_step (i) : span (i+1) * loss i ≤ spent (i+1) - spent i := by
  unfold spent loss span
  have he : (2:ℝ)^i * (1/4:ℝ)^i = (1/2:ℝ)^i := by rw [← mul_pow]; norm_num
  rw [pow_succ,pow_succ (1/2:ℝ)]
  linarith [show 0 ≤ (1/2:ℝ)^i by positivity]

lemma spend_norm (i) : loss i ≤ spent (i+1)-spent i :=
  (le_mul_of_one_le_left (loss_pos i).le (span_min (i+1))).trans (spend_step i)

lemma reduced_cost (i : ℕ) :
    exp (-(64 * (49/32:ℝ)^i)) ≤ loss i := by
  have hh (j : ℕ) : 1 + (j:ℝ)/2 ≤ (49/32:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have he : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ exp (↑i * (-2) + -8) := Real.exp_le_exp.mpr (by linarith [hh i,Nat.cast_nonneg (α := ℝ) i])
    _ = (exp (-1)^2)^i * exp (-1)^8 := by
      rw [Real.exp_add,Real.exp_nat_mul,← Real.exp_nat_mul (-1) 2,← Real.exp_nat_mul (-1) 8]
      norm_num
    _ ≤ ((1/2:ℝ)^2)^i * (1/2:ℝ)^8 := by
      have hp := Real.exp_pos (-1)
      gcongr
    _ = loss i := by unfold loss; norm_num; ring

lemma exponent (i : ℕ) :
    limit i * (dec i / 64 + 2*(dec i/64)^2) -
      limit (i+1)*(dec i/128 - (dec i/128)^2) ≤ -(64*(49/32:ℝ)^i) := by
  have he : (49/32:ℝ)^i = span i * dec i ^ 2 := by
    unfold span dec
    rw [← pow_mul,mul_comm i 2,pow_mul,← mul_pow]
    norm_num
  have hd : dec (i+1) = dec i * (7/8) := pow_succ _ _
  rw [he,limit,limit,hd,span_step]
  have h := mul_nonneg (span_pos i).le (sq_nonneg (dec i))
  have h' := mul_nonneg h (dec_pos i).le
  linarith

lemma discard {F : Frame I} {V : Field I} {t : ℝ} (ht : 0 ≤ t) (i : ℕ)
    (hf : Smooth F (t/2) (limit i) V) (hv : ∀ x, 0 ≤ V x) (x : Cube I) :
    F.tail (rho t) (limit (i+1)) x ≤ loss i * heat t V x := by
  have h0 := dec_pos i
  have h1 := dec_le i
  exact (hf.tail_bound (by linarith) hv ht (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (exponent i) x).trans
    (mul_le_mul_of_nonneg_right (reduced_cost i) (heat_nn ht hv x))

end Split
end FixedHost.Rank
