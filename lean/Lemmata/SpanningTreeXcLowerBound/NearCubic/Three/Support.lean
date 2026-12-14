module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Blocks

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Checking the ordinary and higher rules, the total support budget,
and the two errors in selecting the panel. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

open Filter
variable {n s k t r : ℕ} {L a : ℝ}
set_option exponentiation.threshold 6000

namespace Regime
variable (c : Regime n s k t L a)
include c

lemma Ksmall : (repairs L:ℝ) ≤ n := c.Kbound.trans (c.below_n (by decide))

lemma short (i : Bool) :
    lockTail (lengths L i) (chunk n a) ≤ trigger n L i*risk n a i/16 := by
  have hp := c.ap
  have hl := c.old.Lp
  have hn := c.old.np
  cases i
  · have hd : (1:ℝ) ≤ chunk n a := by exact_mod_cast c.dpos
    refine le_trans ?_ (c.tails false)
    change ((repairs L:ℝ)+1)*(1/2:ℝ)^repairs L/(chunk n a) ≤ _
    exact (div_le_self (by positivity) hd).trans
      (mul_le_mul_of_nonneg_right (add_le_add c.Ksmall le_rfl) (by positivity))
  · change ((Q L:ℝ)+1)*(1/2:ℝ)^Q L/(chunk n a) ≤ 1/L^100*(a^60/n)/16
    rw [← mul_div_assoc]
    apply c.per_chunk (by positivity)
    have he : (Q L:ℝ)+1 ≤ 2*a := by linarith [c.Qle,c.a1]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul he c.Qlow (by positivity) (by positivity))
        (by norm_num)) (by positivity)).trans ?_
    field_simp
    have h : 64 ≤ a^2 := by linarith [c.num (x := 64) (by norm_num), le_self_pow₀ c.a1 (by decide : (2:ℕ) ≠ 0)]
    linarith [le_mul_of_one_le_left (sq_nonneg a) (one_le_pow₀ (n := 400) c.old.L1)]

lemma hit (i : Bool) :
    (lengths L i:ℝ)*trigger n L i + (1/2:ℝ)^(lengths L i) ≤ signal n L i := by
  have hn := c.old.np
  have hl := c.old.Lp
  cases i
  · change (repairs L:ℝ)*(1/(n:ℝ)^2000) + (1/2:ℝ)^(repairs L) ≤ 1/(n:ℝ)^1000
    have h : (1/2:ℝ)^repairs L ≤ 1/(n:ℝ)^2000 :=
      c.low_tail.trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ c.old.n1 (by decide)))
    refine (add_le_add (mul_le_mul_of_nonneg_right c.Ksmall (by positivity)) h).trans ?_
    field_simp
    linarith [pow_le_pow_right₀ c.old.n1 (by decide : 2 ≤ 1000),sq_nonneg ((n:ℝ)-1),c.old.nbig]
  · change (Q L:ℝ)*(1/L^100) + (1/2:ℝ)^Q L ≤ 1/L^80
    have hh : (1/2:ℝ)^Q L ≤ 1/L^100 :=
      c.Qlow.trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ c.old.L1 (by decide)))
    refine (add_le_add (mul_le_mul_of_nonneg_right c.old.Qu (by positivity)) hh).trans ?_
    field_simp
    linarith [pow_le_pow_right₀ c.old.L1 (by decide : 2 ≤ 20),sq_nonneg (L-1),c.old.big]

lemma budget_ok (hr : (r:ℝ) ≤ goal n L) :
    (r:ℝ)*2*(2*(repairs L:ℝ)^2) ≤ ((3*s-2*s:ℕ):ℝ)*maximumLoad n L := by
  have hn := c.old.np
  have hp := c.old.Lp
  have ht : 0 ≤ goal n L := by unfold goal; positivity
  rw [show 3*s-2*s=s by omega]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hr (by norm_num)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) c.old.Kle 2) (by norm_num))
      (by positivity) (by positivity)).trans ?_
  unfold goal maximumLoad
  field_simp
  linarith [c.old.slow,c.old.sp]

lemma owner_ok :
    1000000*levelFee n L*maximumLoad n L + padFee (arity k t) s ≤ 1/256 := by
  have hn := c.old.np
  have hl := c.old.Lp
  have hs := c.old.sp
  have hh : padFee (arity k t) s ≤ 1/1024 := by
    rw [padFee,div_le_iff₀ hs]
    linarith [c.width_hi,c.ample (x := 10^6) (by norm_num) (by decide : 55 < 5000),c.old.slow]
  have he : 1000000*levelFee n L*maximumLoad n L ≤ 1/1024 := by
    unfold levelFee maximumLoad
    field_simp
    norm_num
  linarith

lemma ordinary_ok (hr : (r:ℝ) ≤ goal n L) : (r:ℝ)*(2*tiny n) ≤ tolerance n := by
  have hn := c.old.np
  unfold tiny tolerance
  refine (mul_le_mul_of_nonneg_right (hr.trans c.goal_le) (by positivity)).trans ?_
  field_simp
  linarith [pow_le_pow_right₀ c.old.n1 (by decide : 1 ≤ 497),c.old.nbig]

lemma unusual_ok : 2*(1/L^80) ≤ minority L*floorHigh L := by
  have hp := c.old.Lp
  unfold minority floorHigh
  field_simp
  linarith [pow_le_pow_right₀ c.old.L1 (by decide : 1 ≤ 30),c.old.big]

lemma safety (hr : (r:ℝ) ≤ goal n L) :
    Support n (3*s) r s (arity k t) (chunk n a) (repairs L) (lengths L) (trigger n L)
      (risk n a) (signal n L) (maximumLoad n L) (tolerance n) (floorHigh L) (minority L) := by
  have hl := c.old.Lp
  have hp := c.ap
  have hn := c.old.np
  refine ⟨by omega,le_rfl,c.budget_ok hr,by unfold maximumLoad; positivity,
    c.old.spos,c.dpos,c.room,?_,?_,c.repair_price,c.short,c.tails,?_,c.hit,
    by unfold floorHigh; positivity,c.old.t_le,c.ordinary_ok hr,c.unusual_ok⟩
  · exact fun i => lt_of_lt_of_le (by positivity) (c.trigger_low i)
  · exact fun i => lt_of_lt_of_le (by positivity) (c.rate_lower i)
  · rintro (_|_) <;> simp only [signal,tiny,ite_true,Bool.false_eq_true,ite_false] <;> positivity

lemma additive (hr : (r:ℝ) ≤ goal n L) :
    r * (80*n*arity k t*tolerance n) ≤ (1:ℝ)/4 := by
  have hn := c.old.np
  have hk := c.width_hi.trans (c.below_n (by decide))
  unfold tolerance
  refine (mul_le_mul (hr.trans c.goal_le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity))
      (by positivity)) (by positivity) (by positivity)).trans ?_
  field_simp
  linarith [pow_le_pow_right₀ c.old.n1 (by decide : 1 ≤ 495),c.old.nbig]

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
