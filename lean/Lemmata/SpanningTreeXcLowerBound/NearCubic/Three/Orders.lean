module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Support

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Moment orders, precision cutoffs and bounds on the total number
of exceptional pairs and on pairs at a given first vertex. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

open Filter
variable {n s k t r : ℕ} {L a : ℝ}
set_option exponentiation.threshold 6000

lemma ratio_cost : price ratio ≤ 10^335 := by
  norm_num [price,ratio,BranchingLists.rate]

lemma ordinary_price {m : ℕ} (hm : 0 < m) :
    LinearLayer.budget m ≤ 10^36*(m:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold LinearLayer.budget price LinearLayer.fine BranchingLists.rate
  linarith [one_le_pow₀ (n := 2) h1]

namespace Regime
variable (c : Regime n s k t L a)
include c

lemma cut : (1/4:ℝ)^moments L ≤ tiny n := by
  have hh := c.old.four_lower 1000 (moments L) (by simpa [moments] using Nat.le_ceil (1000*L))
  rw [div_pow,one_pow,tiny]
  exact one_div_le_one_div_of_le (pow_pos c.old.np _) hh

lemma floor_ok : Floors (Q L) (arity k t+1) (floorHigh L) := by
  have hp := c.old.Lp
  refine ⟨c.old.floor_ok.pos,c.old.Qpos,?_,c.old.floor_ok.steps⟩
  rw [div_pow,one_pow,mul_one_div,floorHigh]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) c.old.Qbig).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hk : ((arity k t+1:ℕ):ℝ) ≤ L^2 := by
    rw [Nat.cast_add,Nat.cast_one,← c.power,← pow_mul]
    linarith [c.width_hi,c.bump (x := 2) (by norm_num) (by decide : 55 < 50*2),
      one_le_pow₀ (n := 55) c.a1]
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ c.old.L1 (by decide)

lemma width_pos : (0:ℝ) < arity k t := lt_of_lt_of_le (pow_pos c.ap _) c.width_lo
lemma width1 : (1:ℝ) ≤ arity k t := (one_le_pow₀ c.a1).trans c.width_lo
lemma ratio_upper : ratio ≤ fine (arity k t) := by
  have h := c.num (x := ratio) (by norm_num [ratio])
  unfold fine
  linarith [c.width_lo,le_self_pow₀ c.a1 (by decide : (54:ℕ) ≠ 0),c.ap]
lemma u1 : 1 ≤ precise a := one_le_pow₀ c.a1
lemma u_upper : precise a ≤ fine (arity k t) := by
  unfold precise fine
  linarith [c.width_lo,pow_le_pow_right₀ c.a1 (by decide : 24 ≤ 54),c.width_pos]

lemma inverse : 1/radius (moments L) (arity k t) ≤ 10^6*a^160 := by
  have hp := c.ap
  have he : 1/radius (moments L) (arity k t) =
      1/base (moments L) * (8*(arity k t:ℝ))^2 := by
    have hk := c.width_pos
    have hq := c.old.qpos
    unfold radius base BranchingLists.theta width BranchingMoment.rho
    field_simp
  have hθ := c.old.tp
  rw [he]
  refine (mul_le_mul c.old.inv_t (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left c.width_hi (by norm_num : (0:ℝ) ≤ 8)) 2) (by positivity)
    (by have := c.old.Lp; positivity)).trans ?_
  rw [← c.power]
  linarith [pow_pos hp 160]

lemma fits : (arity k t:ℝ) ≤ s*radius (moments L) (arity k t) := by
  have : NeZero (arity k t) := ⟨(show 0 < arity k t by exact_mod_cast c.width_pos).ne'⟩
  have hp := c.ap
  have ht := radius_pos c.old.qpos (arity k t)
  have he := mul_le_mul c.width_hi c.inverse (by positivity) (by positivity)
  rw [mul_one_div] at he
  apply (div_le_iff₀ ht).mp
  refine he.trans ?_
  linarith [c.ample (x := 10^8) (by norm_num) (by decide : 215 < 5000),c.old.slow,c.old.sp]

lemma energy : 2*(arity k t:ℝ)^2 ≤ s*base (moments L) := by
  have hp := c.ap
  have ht := c.old.tp
  apply (div_le_iff₀ ht).mp
  rw [← mul_one_div]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) c.width_hi 2) (by norm_num))
    c.old.inv_t (by positivity) (by positivity)).trans ?_
  rw [← c.power]
  linarith [c.ample (x := 10^6) (by norm_num) (by decide : 160 < 5000),c.old.slow,c.old.sp]

lemma low_size : 6 ≤ s*base (moments L) := by
  have he : 2 ≤ (arity k t:ℝ) := by
    linarith [c.width_lo,le_self_pow₀ c.a1 (by decide : (54:ℕ) ≠ 0),
      c.num (x := 2) (by norm_num)]
  nlinarith [c.energy]

lemma high_size : 6 ≤ s*base (Q L) := by
  have hq : (Q L:ℝ) ≤ (moments L:ℝ) := by
    unfold moments
    linarith [c.old.Qu,c.old.Lp,Nat.le_ceil (1000*L)]
  refine c.low_size.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [scalar_eq,scalar_eq]
  exact one_div_le_one_div_of_le (by have := c.old.Qp; positivity) (by linarith)

lemma low_count {d : ℕ} (hd : d ≤ 3) :
    count (price ratio) (base (moments L)) d ≤ 10^347 * L^d := by
  have ht := c.old.tp
  have hp := c.old.Lp
  unfold count
  refine (mul_le_mul ratio_cost (pow_le_pow_left₀ (by positivity) c.old.inv_t d)
    (by positivity) (by positivity)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10^4) hd) (by positivity)).trans
      (by norm_num)) (by positivity)

lemma high_count_ratio {d : ℕ} (hd : d ≤ 3) :
    count (highPrice (Q L) ratio) (base (Q L)) d ≤ 10^340 * a := by
  refine (high_count c.old.Qpos ratio_unit hd).trans ?_
  rw [ratio,mul_right_comm]
  exact mul_le_mul (by norm_num) c.small_Q (by positivity) (by positivity)

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
