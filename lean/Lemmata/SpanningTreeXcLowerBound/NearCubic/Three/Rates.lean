module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Orders

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The critical estimate for label load. The total count per product
is quadratic in L and the count at a prescribed first label is linear. -/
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

lemma a_le_L : a ≤ L :=
  (le_self_pow₀ c.a1 (by decide : (50:ℕ) ≠ 0)).trans c.power.le

lemma both :
    cost (price ratio) (base (moments L)) s 2 2 +
    cost (highPrice (Q L) ratio) (base (Q L)) s 2 2 ≤
      (repairs L:ℝ)*levelFee n L := by
  have hp := c.old.Lp
  have hn := c.old.np
  have hs := c.old.sp
  have hk : L ≤ (repairs L:ℝ) := by
    unfold repairs
    linarith [Nat.le_ceil (10000*L)]
  have hh : count (price ratio) (base (moments L)) 2 +
      count (highPrice (Q L) ratio) (base (Q L)) 2 ≤ 10^348*L^2 := by
    linarith [c.low_count (by decide : 2 ≤ 3),c.high_count_ratio (by decide : 2 ≤ 3),
      c.a_le_L,le_self_pow₀ c.old.L1 (by decide : (2:ℕ) ≠ 0)]
  rw [pair_eq,pair_eq,← add_mul]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by unfold levelFee; positivity))
  unfold levelFee
  field_simp
  linarith [pow_le_pow_left₀ hn.le c.old.slow 2,sq_nonneg (s:ℝ)]

lemma given :
    (2*price ratio/base (moments L) + highPrice (Q L) ratio/(base (Q L))^2) /
      (s:ℝ)^2 ≤ levelFee n L := by
  have hp := c.old.Lp
  have hn := c.old.np
  have hs := c.old.sp
  have hh : 2*price ratio/base (moments L) + highPrice (Q L) ratio/(base (Q L))^2 ≤
      10^348*L := by
    have ht := c.low_count (by decide : 1 ≤ 3)
    have hu := c.high_count_ratio (by decide : 2 ≤ 3)
    simp only [count,pow_one,one_div_pow,mul_one_div] at ht hu
    rw [mul_div_assoc]
    linarith [c.a_le_L]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans ?_
  unfold levelFee
  field_simp
  linarith [pow_le_pow_left₀ hn.le c.old.slow 2,sq_nonneg (s:ℝ)]

theorem parameters :
    Parameters (arity k t) s (repairs L) (moments L) (Q L)
      (tiny n) (tolerance n) (floorHigh L) ratio (precise a) (levelFee n L) := by
  have hn := c.old.np
  have hp := c.old.Lp
  have ht : tiny n ≤ tolerance n := one_div_le_one_div_of_le (pow_pos hn _)
    (pow_le_pow_right₀ c.old.n1 (by decide))
  exact ⟨c.old.qpos,c.cut,c.floor_ok,ht,c.old.t_le,c.u1,c.u_upper,ratio_unit,c.ratio_upper,
    c.low_size,c.high_size,c.fits,c.energy,by unfold levelFee; positivity,c.both,c.given⟩

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
