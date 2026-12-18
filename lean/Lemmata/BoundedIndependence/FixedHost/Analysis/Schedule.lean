module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Align
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

namespace Improve
open Split

/-!
After the first phase use an increasing geometric sequence of durations.
The countdown k is the number of steps left after the current one. The
forward index j records how many corrections have already been done.
-/
def big := exp 300 * 1073741824
def unit (k : ℕ) := (3/4:ℝ)^k
def tick (u : ℝ) (k : ℕ) := u/8 * unit k
def atTime (u : ℝ) (k : ℕ) := u/2 * (1+unit k)
def cap (p : ℝ) (k : ℕ) := big * p * unit k * (1+dec k)
def delta (j : ℕ) := exp (-2 * span j) / 4
def allowance (p : ℝ) (j : ℕ) := exp (4 * span j - 64*p)

lemma big_lower : 1073741824 ≤ big :=
  le_mul_of_one_le_left (by norm_num) (Real.one_le_exp_iff.mpr (by norm_num))
lemma big_pos : 0 < big := by linarith [big_lower]
lemma unit_pos (k : ℕ) : 0 < unit k := by unfold unit; positivity
lemma unit_le (k : ℕ) : unit k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma unit_step (k) : unit (k+1) = unit k * (3/4) := pow_succ _ _
lemma tick_pos {u : ℝ} (hu : 0 < u) (k : ℕ) : 0 < tick u k :=
  mul_pos (by positivity) (unit_pos k)
lemma tick_step (u : ℝ) (k : ℕ) : tick u (k+1) = tick u k * (3/4) := by
  rw [tick,unit_step,tick,mul_assoc]
lemma time_min {u : ℝ} (hu : 0 < u) (k : ℕ) : u/2 ≤ atTime u k :=
  le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (unit_pos k).le)
lemma time_positive {u : ℝ} (hu : 0 < u) (k : ℕ) : 0 < atTime u k :=
  (show 0 < u/2 by positivity).trans_le (time_min hu k)
lemma time_step (u : ℝ) (k : ℕ) : atTime u (k+1) + tick u k = atTime u k := by
  rw [atTime,unit_step,tick,atTime]
  ring

lemma delta_pos (j) : 0 < delta j := by unfold delta; positivity
lemma delta_step (j) : delta (j+1) = 4*delta j^2 := by
  rw [delta,span_step,show -2 * (span j * 2) = -2 * span j + -2 * span j by ring,
    Real.exp_add,delta]
  ring

lemma allowance_step (p : ℝ) (j : ℕ) : 4 * allowance p j ≤ allowance p (j+1) := by
  rw [allowance,allowance,span_step,
    show 4*(span j*2)-64*p = 4*span j+(4*span j-64*p) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4*span j),span_min j])
    (Real.exp_pos _).le

lemma tail_delta (j : ℕ) : exp (-32*span j) ≤ delta j^2 := by
  rw [delta,div_pow,sq (exp _),← Real.exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 4^2)]
  have he : -2*span j + -2*span j = -32*span j + 28*span j := by ring
  rw [he,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (28*span j),span_min j])
    (Real.exp_pos _).le

lemma span_add (j k : ℕ) : span (j+k) = span j * span k := pow_add _ _ _

lemma rate_product (j k : ℕ) :
    span j ≤ span (j+k) * unit k * dec k ^ 2 := by
  have hh : span k * unit k * dec k ^ 2 = (2 * (3/4) * (7/8)^2 : ℝ)^k := by
    unfold span unit dec
    rw [← pow_mul,mul_comm k 2,pow_mul,← mul_pow,← mul_pow]
  rw [span_add,mul_assoc,mul_assoc,← mul_assoc (span k),hh]
  exact le_mul_of_one_le_right (span_pos _).le (one_le_pow₀ (by norm_num))

lemma rate_exponent (j k : ℕ) :
    cap (span (j+k)) (k+1) * (dec k/128+2*(dec k/128)^2) -
    cap (span (j+k)) k * (3/4*(dec k/128)-(3/4*(dec k/128))^2) ≤ -32*span j := by
  let z := span (j+k) * unit k
  have hz : 0 ≤ z := mul_nonneg (span_pos _).le (unit_pos k).le
  have hx : 0 ≤ big * z := mul_nonneg big_pos.le hz
  have h1 : 0 ≤ big*z * dec k^2 := mul_nonneg hx (sq_nonneg _)
  have h2 := mul_le_of_le_one_right h1 (dec_le k)
  have h3 := mul_le_mul_of_nonneg_right big_lower (mul_nonneg hz (sq_nonneg (dec k)))
  have h4 : span j ≤ z*dec k^2 := rate_product j k
  have hd : dec (k+1) = dec k * (7/8) := pow_succ _ _
  rw [cap,cap,unit_step,hd]
  unfold z at *
  linarith only [h1,h2,h3,h4,span_pos j]

lemma later_tail {F : Frame I} {U : Field I} {u : ℝ} (hu : 0 < u)
    (j k : ℕ) (hU : ∀ x, 0 ≤ U x)
    (hf : Smooth F (tick u (k+1)) (cap (span (j+k)) (k+1)) U) (x : Cube I) :
    F.tail (rho (tick u k)) (cap (span (j+k)) k) x ≤
      delta j^2 * heat (tick u k) U x := by
  have hd := dec_pos k
  have hd' := dec_le k
  have ht := tick_pos hu k
  exact (hf.tail_bound (tick_pos hu _).le hU ht.le (by linarith) (by linarith)
    (by linarith) (by linarith) (by rw [tick_step]; exact le_of_eq (by ring))
    (rate_exponent j k) x).trans
    (mul_le_mul_of_nonneg_right (tail_delta j) (heat_nn ht.le hU x))

lemma begin_large (k : ℕ) : 1 + (k:ℝ)/2 ≤ span k * unit k := by
  induction k with
  | zero => norm_num [span,unit]
  | succ k ih =>
    rw [span_step,unit_step]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]

lemma begin_factor (k : ℕ) :
    exp (-4096 * (span k*unit k)) * (128*span k) ≤ delta 0 ^ 2 := by
  have h1 : span k ≤ exp (k:ℝ) := by
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) k
  calc
    _ ≤ exp (-4096-(k:ℝ)) * (128*exp (k:ℝ)) :=
      mul_le_mul (Real.exp_le_exp.mpr
        (by linarith [begin_large k,Nat.cast_nonneg (α := ℝ) k]))
        (by linarith) (mul_nonneg (by norm_num) (span_pos k).le) (Real.exp_pos _).le
    _ = exp (-4096)*128 := by
      rw [mul_left_comm _ (128:ℝ),← Real.exp_add,sub_add_cancel,mul_comm]
    _ ≤ _ := by
      rw [delta,show span 0 = 1 by rfl,div_pow,sq (exp _),← Real.exp_add,
        le_div_iff₀ (by norm_num : (0:ℝ) < 4^2),mul_assoc]
      rw [show (-2:ℝ)*1 + -2*1 = -4096 + 4092 by norm_num,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 4092]) (Real.exp_pos _).le

lemma start_exponent (k : ℕ) :
    65536 * span k * (unit k/4+2*(unit k/4)^2) -
    cap (span k) k * (exp (-300)/4 - (exp (-300)/4)^2) ≤
      -4096 * (span k*unit k) := by
  have hu := unit_pos k
  have hv := span_pos k
  have hh : exp (-300) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have he : exp (-300)/8 ≤ exp (-300)/4 - (exp (-300)/4)^2 := by
    nlinarith [Real.exp_pos (-300)]
  have hc : big * span k * unit k ≤ cap (span k) k :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg big_pos.le hv.le) hu.le)
      (by linarith [dec_pos k])
  have hl := mul_le_mul hc he (by positivity) ((mul_nonneg
    (mul_nonneg big_pos.le hv.le) hu.le).trans hc)
  have hl' : big * span k * unit k * (exp (-300)/8) = 134217728 * (span k * unit k) := by
    unfold big
    rw [Real.exp_neg]
    field_simp
    ring
  rw [hl'] at hl
  have h1 := mul_le_mul_of_nonneg_left
    (show unit k/4 + 2*(unit k/4)^2 ≤ unit k by nlinarith [unit_le k])
    (show 0 ≤ 65536 * span k by positivity)
  linarith [mul_nonneg hv.le hu.le]

lemma begin_tail {F : Frame I} {U : Field I} {u : ℝ} (hu : 0 < u)
    (k : ℕ) (hU : ∀ x, 0 ≤ U x)
    (hf : Smooth F (atTime u (k+1)*exp (-300)/4) (65536*span k)
      (fun x => 128*span k*U x)) (x : Cube I) :
    F.tail (rho (tick u k)) (cap (span k) k) x ≤
      delta 0 ^ 2 * heat (tick u k) U x := by
  have hp := span_pos k
  have hq := unit_pos k
  have ht := tick_pos hu k
  have ha := time_positive hu (k+1)
  have he : exp (-300) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hh : tick u k * (exp (-300)/4) ≤ atTime u (k+1)*exp (-300)/4 * (unit k/4) := by
    unfold tick
    linarith [mul_le_mul_of_nonneg_right (time_min hu (k+1))
      (show 0 ≤ unit k * exp (-300) by positivity)]
  have hs := hf.tail_bound (by positivity)
    (fun z => mul_nonneg (by positivity) (hU z)) ht.le (by positivity)
    (by linarith [unit_le k]) (by positivity) (by linarith) hh (start_exponent k) x
  rw [heat_mul] at hs
  refine hs.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (begin_factor k) (heat_nn ht.le hU x)

end Improve
end FixedHost.Rank
