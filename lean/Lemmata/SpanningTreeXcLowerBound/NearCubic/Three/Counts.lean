module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Wall

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Here only charges for the pairs in the coarser list determine
the leading exponent. The finer lists are billed only on neighborhoods. -/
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

lemma factor_price {d : ℕ} (hd : d ≤ 3) :
    count (price ratio) (base (moments L)) d ≤ a^151 := by
  refine (c.low_count hd).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c.old.L1 hd) (by positivity)).trans ?_
  rw [← c.power,← pow_mul]
  exact c.bump (by norm_num) (by decide)

lemma first_weight :
    20480*(arity k t:ℝ)*floorHigh L ≤ 1/a^440 := by
  have hp := c.ap
  have hl := c.old.Lp
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.width_hi
    (by norm_num : (0:ℝ) ≤ 20480)) (by unfold floorHigh; positivity)).trans ?_
  rw [floorHigh,← c.power]
  field_simp
  linarith [c.num (x := 20480) (by norm_num), le_self_pow₀ c.a1 (by decide : (5:ℕ) ≠ 0)]

lemma weighted_low {d : ℕ} (hd : d ≤ 3) :
    20480*(arity k t:ℝ)*floorHigh L * count (price ratio) (base (moments L)) d ≤ 1/a^200 := by
  have ha := c.ap
  refine (mul_le_mul c.first_weight (c.factor_price hd)
    (count_nn (price_nn _) c.old.tp _) (by positivity)).trans ?_
  field_simp
  exact one_le_pow₀ c.a1

lemma weighted_pairs {d : ℕ} (hd : d ≤ 3) :
    (∑ l, weights (arity k t) (floorHigh L) (precise a) l *
      count (charges (Q L) ratio l) (scales (moments L) (Q L) l) d) ≤ a^2 := by
  have ha := c.ap
  have h0 := (c.weighted_low hd).trans (div_le_self zero_le_one (one_le_pow₀ c.a1))
  have h1 : 288*(1/precise a)*count (highPrice (Q L) ratio) (base (Q L)) d ≤ 10^343*a := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_self zero_le_one c.u1)
      (by norm_num : (0:ℝ) ≤ 288)) (c.high_count_ratio hd)
        (count_nn (highPrice_nn _ _) (base_pos c.old.Qpos) _) (by norm_num)).trans ?_
    linarith
  have h2 := c.high_count_ratio hd
  rw [tier_sum]
  simp only [weights,charges,scales,tiers,one_mul]
  have he := c.bump (x := 10^344) (by norm_num) (by decide : 1 < 2)
  rw [pow_one] at he
  linarith [c.a1]

lemma fine_low :
    count (LinearLayer.budget (arity k t)) (base (moments L)) 3 ≤ a^261 := by
  have hp := c.ap
  have hq := c.old.tp
  have hl := c.old.Lp
  have hh : LinearLayer.budget (arity k t) ≤ 10^36*(a^55)^2 :=
    (ordinary_price (by exact_mod_cast c.width_pos)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.width_pos.le c.width_hi 2) (by positivity))
  refine (mul_le_mul hh (pow_le_pow_left₀ (by positivity) c.old.inv_t 3)
    (by positivity) (by positivity)).trans ?_
  rw [← c.power]
  linarith [c.bump (x := 10^49) (by norm_num) (by decide : 260 < 261),pow_pos hp 260]

lemma weighted_wedges :
    (∑ l, weights (arity k t) (floorHigh L) (precise a) l *
      count (prices (arity k t) (Q L) (precise a) l) (scales (moments L) (Q L) l) 3)
      ≤ a^89 := by
  have ha := c.ap
  have hm := c.width_pos
  have hu := c.u1
  have h0 : 20480*(arity k t:ℝ)*floorHigh L *
      count (LinearLayer.budget (arity k t)) (base (moments L)) 3 ≤ 1 := by
    refine (mul_le_mul c.first_weight c.fine_low (count_nn (budget_nn _) c.old.tp _)
      (by positivity)).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ c.a1 (by decide))
  have h1 : 288*(1/precise a) * count (highPrice (Q L) (fine (arity k t))) (base (Q L)) 3 ≤
      10^45*a^87 := by
    have hb : 1 ≤ fine (arity k t) := by unfold fine; linarith [c.width1]
    have hh := high_count c.old.Qpos hb (by decide : 3 ≤ 3)
    have hf : fine (arity k t) ≤ 10*a^55 := mul_le_mul_of_nonneg_left c.width_hi (by norm_num)
    refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left c.small_Q (by positivity))
      (pow_le_pow_left₀ (by unfold fine; positivity) hf 2) (by positivity) (by positivity)))
      (by unfold precise; positivity : 0 ≤ 288*(1/precise a))).trans ?_
    rw [precise]
    field_simp
    norm_num
  have h2 : count (highPrice (Q L) (precise a)) (base (Q L)) 3 ≤ 10^40*a^49 := by
    refine (high_count c.old.Qpos hu (by decide)).trans ?_
    rw [precise,← pow_mul,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c.small_Q (by positivity))
      (by positivity)).trans ?_
    rw [← pow_succ']
  rw [tier_sum]
  simp only [weights,prices,scales,tiers,one_mul]
  linarith [c.bump (x := 10^46) (by norm_num) (by decide : 87 < 89),
    pow_le_pow_right₀ c.a1 (by decide : 49 ≤ 87),one_le_pow₀ (n := 87) c.a1]

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
