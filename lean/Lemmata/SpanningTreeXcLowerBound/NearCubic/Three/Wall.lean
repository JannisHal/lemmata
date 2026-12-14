module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Rates

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Compared with the cubic target, collisions and degree-four
obstructions have a spare factor of n. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

open Filter
variable {n s k t r : ℕ} {L a : ℝ}
set_option exponentiation.threshold 6000

lemma scale_cost (P θ : ℝ) (s h d : ℕ) :
    cost P θ s h d = count P θ d * ((h:ℝ)/s)^d := by
  simp only [cost,count]
  rw [mul_assoc,← mul_pow,div_mul_div_comm,one_mul,mul_comm θ]

namespace Regime
variable (c : Regime n s k t L a)
include c

lemma width_n : (arity k t:ℝ) ≤ n := c.width_hi.trans (c.below_n (by decide))

lemma collision : (arity k t:ℝ)*((arity k t:ℝ)/s) ≤ 1/8 := by
  rw [← mul_div_assoc,div_le_iff₀ c.old.sp]
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) c.width_hi 2,
    c.ample (x := 1000) (by norm_num) (by decide : 110 < 5000),c.old.slow,c.old.sp]

lemma bill_wall : wallPrice (arity k t) ≤ a^166 := by
  have hm := c.width_pos
  have hb := ordinary_price (m := arity k t) (by exact_mod_cast hm)
  have hp := c.ap
  have h0 := budget_nn (arity k t)
  have hh : (arity k t:ℝ)+3 ≤ 4*a^55 := by linarith [c.width_hi,c.width1]
  refine (mul_le_mul hh (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hm.le c.width_hi 2) (by positivity))) (by norm_num))
    (by positivity) (by positivity)).trans ?_
  linarith [c.bump (x := 10^38) (by norm_num) (by decide : 165 < 166),pow_pos hp 165]

lemma wall_inv : 1/radius (moments L) (arity k t) ≤ a^161 :=
  c.inverse.trans (c.bump (by norm_num) (by decide))

lemma rel_size : (arity k t:ℝ)/s ≤ a^56/n := by
  have hn := c.old.np
  rw [div_le_div_iff₀ c.old.sp hn]
  have hh : 16*(arity k t:ℝ) ≤ a^56 :=
    (mul_le_mul_of_nonneg_left c.width_hi (by norm_num)).trans (c.bump (by norm_num) (by decide))
  linarith [mul_le_mul_of_nonneg_left c.old.slow c.width_pos.le,
    mul_le_mul_of_nonneg_right hh c.old.sp.le]

lemma block_price {P : ℝ} (hP : P ≤ a^2600) :
    cost P 1 s (arity k t) 4 ≤ a^3000/(n:ℝ)^4 := by
  have ha := c.ap
  have hn := c.old.np
  rw [cost,mul_one]
  refine (mul_le_mul hP (pow_le_pow_left₀ (by positivity) c.rel_size 4)
    (by positivity) (by positivity)).trans ?_
  rw [div_pow,← mul_div_assoc,← pow_mul,← pow_add]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ c.a1 (by decide)) (by positivity)

lemma wall_all (hr : (r:ℝ) ≤ goal n L) :
    (r:ℝ)*fourPrice (wallPrice (arity k t)) (radius (moments L) (arity k t))
      s (arity k t) ≤ 1/16 := by
  have : NeZero (arity k t) := ⟨(show 0 < arity k t by exact_mod_cast c.width_pos).ne'⟩
  let w := wallPrice (arity k t)
  let x := radius (moments L) (arity k t)
  have hx : 0 < x := radius_pos c.old.qpos _
  have hw : 0 ≤ w := by
    have := budget_nn (arity k t)
    unfold w wallPrice
    positivity
  have ha := c.ap
  have hn := c.old.np
  have h4 : count w x 4 ≤ a^2600 := by
    refine (mul_le_mul c.bill_wall (pow_le_pow_left₀ (by positivity) c.wall_inv 4)
      (by positivity) (by positivity)).trans ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ c.a1 (by decide)
  have h₁ : (3*w/x^3)^4 ≤ a^2600 := by
    rw [← mul_one_div,← one_div_pow]
    have hh := mul_le_mul (mul_le_mul (c.num (x := 3) (by norm_num)) c.bill_wall hw ha.le)
      (pow_le_pow_left₀ (by positivity) c.wall_inv 3) (by positivity) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) hh 4).trans ?_
    rw [← pow_succ',← pow_mul,← pow_add,← pow_mul]
  have h₂ : cost w x s (arity k t) 4 ≤ a^3000/(n:ℝ)^4 := by
    rw [scale_cost]
    have hh := c.block_price h4
    rwa [cost,mul_one] at hh
  have h₃ := c.block_price h₁
  have hf : 0 ≤ fourPrice w x s (arity k t) := by unfold fourPrice cost; positivity
  refine (mul_le_mul (hr.trans c.goal_le) (add_le_add h₂ h₃) hf (by positivity)).trans ?_
  field_simp
  linarith [c.ample (x := 32) (by norm_num) (by decide : 3000 < 5000)]

lemma silent_all (hr : (r:ℝ) ≤ goal n L) :
    (r:ℝ)*(quietFee s (tiny n) (tolerance n) +
      (arity k t+2)*quietFee s (tiny n) (tolerance n)) ≤ 1/16 := by
  have hn := c.old.np
  have hl := c.old.nbig
  have hs : (s:ℝ)+1 ≤ 2*n := by
    have h : (s:ℝ) ≤ n := by exact_mod_cast (show s ≤ n by have := c.old.shi; omega)
    linarith
  have hm : 1+((arity k t:ℝ)+2) ≤ 2*n := by linarith [c.width_n]
  rw [← one_add_mul,quietFee]
  unfold tiny tolerance
  refine (mul_le_mul (hr.trans c.goal_le)
    (mul_le_mul hm (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs 3) (by positivity)) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  field_simp
  linarith [pow_le_pow_right₀ c.old.n1 (by decide : 2 ≤ 493),
    pow_le_pow_left₀ (by norm_num) hl 2]

lemma auxiliary_cost (hr : (r:ℝ) ≤ goal n L) :
    (r:ℝ)*ambientFee (arity k t) s (moments L) (tiny n) (tolerance n) ≤ 1/8 := by
  rw [ambientFee,mul_add]
  linarith [c.wall_all hr,c.silent_all hr]

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
