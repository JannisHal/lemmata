module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Scale

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The growth of the short arms costs a small power in assignment,
but removes the tip discrepancy. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

open Filter
variable {n s k t r : ℕ} {L a : ℝ}
set_option exponentiation.threshold 6000

lemma ratio_unit : 1 ≤ ratio := by norm_num [ratio]

namespace Regime
variable (c : Regime n s k t L a)
include c

lemma small_Q : (Q L:ℝ)^11 ≤ a := by
  have he : log L = 50*log a := by rw [← c.power,log_pow]; norm_num
  have hh := dominates c.deep
  rw [exp_log c.ap] at hh
  have hp := log_nonneg c.a1
  have hq : (Q L:ℝ) ≤ 10^5*log a := by linarith [c.old.Qle]
  refine (pow_le_pow_left₀ (by positivity) hq 11).trans (le_trans ?_ hh)
  rw [mul_pow]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith [c.deep]) (by decide))
    (by positivity) (by positivity)

lemma Qle : (Q L:ℝ) ≤ a := (le_self_pow₀ c.old.Q1 (by decide)).trans c.small_Q

lemma Qlow : (1/2:ℝ)^(Q L) ≤ 1/L^500 := by
  have hh : (L^500)^2 ≤ ((2:ℝ)^(Q L))^2 := by
    rw [← pow_mul,pow_right_comm,show (2:ℝ)^2 = 4 by norm_num]
    exact c.old.Qbig
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (pow_pos c.old.Lp _) (le_of_sq_le_sq hh (by positivity))

lemma long : (1000:ℝ)^(t+3) ≤ a^3 := by
  have h : 1000 ≤ exp 10 := by
    rw [show (10:ℝ) = ↑(10:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (1000:ℝ) ≤ 2^10)
      (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _)
  refine (pow_le_pow_left₀ (by norm_num) h _).trans ?_
  rw [← exp_nat_mul,← exp_log c.ap,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [c.thi,c.deep]

lemma inflation : (8:ℝ)^(t+2) ≤ a^3 :=
  ((pow_le_pow_left₀ (by norm_num) (by norm_num : (8:ℝ) ≤ 1000) _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))).trans c.long

lemma under_tip : (k:ℝ)*tipWt t ratio ≤ 1/4 := by
  have hl : (1:ℝ) ≤ t := by linarith [c.tlo,c.deep]
  have hl' : 1 ≤ t := by exact_mod_cast hl
  have hr : exp 225 ≤ ratio := by
    rw [show (225:ℝ) = ↑(225:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le BranchingScale.exp_one_four 225).trans
      (by norm_num [ratio])
  have hb : a^55 ≤ ratio^(t-1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hr _)
    rw [← exp_log c.ap,← exp_nat_mul,← exp_nat_mul,exp_le_exp,Nat.cast_sub hl']
    push_cast
    linarith [c.tlo,c.deep]
  have hpos := zero_lt_one.trans_le ratio_unit
  rw [tipWt,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  linarith [c.khi,c.bump (x := 8) (by norm_num) (by decide : 54 < 55)]

lemma open_rate : 2*L ≤ (k:ℝ)*opening t := by
  rw [opening,div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),← c.power]
  have hp := c.ap
  refine (mul_le_mul_of_nonneg_left c.long (by positivity)).trans (le_trans ?_ c.klo)
  rw [mul_assoc,← pow_add]
  exact c.bump (by norm_num) (by decide)

lemma no_owner : (2*s:ℝ)*(1-opening t)^k ≤ 1/8 := by
  have hn := c.old.np
  have hh : (1-opening t)^k ≤ 1/(n:ℝ)^2 := by
    calc
      _ ≤ (exp (-(opening t)))^k := pow_le_pow_left₀ (sub_nonneg.mpr (opening_le t))
        (by linarith [add_one_le_exp (-(opening t))]) _
      _ = exp (↑k * -(opening t)) := by rw [exp_nat_mul]
      _ ≤ exp (-(↑(2:ℕ)*L)) := by
        rw [exp_le_exp]
        push_cast
        linarith [c.open_rate]
      _ = _ := by rw [exp_neg,exp_nat_mul,c.old.expL,one_div]
  have hb : (2*s:ℝ) ≤ n := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using c.old.bmax
  refine (mul_le_mul hb hh (pow_nonneg (sub_nonneg.mpr (opening_le t)) _) hn.le).trans ?_
  field_simp
  linarith [c.old.nbig]

lemma tall : (n:ℝ)^2 ≤ 2^(arity k t) := by
  have h0 : (branches n:ℝ) ≤ arity k t :=
    c.old.khi.trans (by rw [← c.power]; exact (c.bump (by norm_num) (by decide)).trans c.width_lo)
  exact c.old.tall.trans (pow_le_pow_right₀ (by norm_num) (Nat.cast_le.mp h0))

lemma goal_le : goal n L ≤ (n:ℝ)^3 := by
  unfold goal
  exact div_le_self (by positivity) (by linarith [one_le_pow₀ (n := 3) c.old.L1])

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
