module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Rates

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The ordinary list controls the cost of allocating owners. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open Filter
variable {n s k r : ℕ} {L : ℝ}
set_option exponentiation.threshold 2500

lemma pair_eq (s : ℕ) (P θ : ℝ) :
    cost P θ s 2 2 = count P θ 2 * (2/(s:ℝ))^2 := by
  simp only [cost,count,Nat.cast_ofNat]
  rw [mul_assoc,← mul_pow,div_mul_div_comm,one_mul,mul_comm θ]

lemma triple_eq (s : ℕ) (P θ : ℝ) :
    cost P θ s 3 3 = count P θ 3 * (3/(s:ℝ))^3 := by
  simp only [cost,count,Nat.cast_ofNat]
  rw [mul_assoc,← mul_pow,div_mul_div_comm,one_mul,mul_comm θ]

namespace Large
variable (c : Large n s k L)
include c

lemma enough : 4*(k:ℝ) ≤ s*radius (moments L) k := by
  have hp := c.Lp
  have hn := c.np
  have ht := c.xp
  have hb := c.sp
  have hi : 1/((s:ℝ)*radius (moments L) k) ≤ 2*(10^11*L^3/n) := by
    have hh := mul_le_mul_of_nonneg_left c.inv_bx (by norm_num : (0:ℝ) ≤ 2)
    refine le_trans ?_ hh
    push_cast
    exact le_of_eq (by field_simp)
  have hs : 4*(k:ℝ)*(1/((s:ℝ)*radius (moments L) k)) ≤ 1 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left c.khi (by norm_num))
      hi (by positivity) (by positivity)).trans ?_
    field_simp
    linarith [c.dom (x := 10^15) (by norm_num) (by decide : 4 ≤ 50),pow_pos hp 4]
  rwa [mul_one_div,div_le_one (by positivity)] at hs

lemma size_low : 3 ≤ (s:ℝ)*base (moments L) := by
  have : NeZero k := ⟨c.kpos.ne'⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radius_base c.qpos k) (by positivity))
  linarith [c.enough,c.klo,c.big]

lemma size_high : 3 ≤ (s:ℝ)*base (Q L) := by
  have hh : (Q L:ℝ) ≤ (moments L:ℝ) := by
    unfold moments
    linarith [c.Qu,c.Lp,Nat.le_ceil (1000*L)]
  refine c.size_low.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [scalar_eq,scalar_eq]
  exact one_div_le_one_div_of_le (by have := c.Qp; positivity) (by linarith)

lemma both :
    cost (LinearLayer.budget k) (base (moments L)) s 2 2 +
    cost (highPrice (Q L) (fine k)) (base (Q L)) s 2 2 ≤
      (repairs L:ℝ)*linkFee n L := by
  have hp := c.Lp
  have hn := c.np
  have hs := c.sp
  have hk : L ≤ (repairs L:ℝ) := by
    unfold repairs
    linarith [Nat.le_ceil (10000*L)]
  have hh : count (LinearLayer.budget k) (base (moments L)) 2 +
      count (highPrice (Q L) (fine k)) (base (Q L)) 2 ≤ 10^53*L^4 := by
    have ht := c.cost_low (d := 2) (by decide)
    norm_num at ht
    have hu : (Q L:ℝ)^11 ≤ L^2 :=
      (c.Qpow (by decide)).trans (le_self_pow₀ c.L1 (by decide))
    linarith [c.cost_high (d := 2) (by decide),mul_le_mul_of_nonneg_right hu (sq_nonneg L),
      pow_pos hp 4]
  rw [pair_eq,pair_eq,← add_mul]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by unfold linkFee; positivity))
  unfold linkFee
  field_simp
  linarith [pow_le_pow_left₀ hn.le c.slow 2,sq_nonneg (s:ℝ)]

lemma given :
    (2*LinearLayer.budget k/base (moments L) + highPrice (Q L) (fine k)/(base (Q L))^2) /
      (s:ℝ)^2 ≤ linkFee n L := by
  have hp := c.Lp
  have hn := c.np
  have hs := c.sp
  have hh : 2*LinearLayer.budget k/base (moments L) +
      highPrice (Q L) (fine k)/(base (Q L))^2 ≤ 10^53*L^3 := by
    have ht := c.cost_low (d := 1) (by decide)
    have hu := c.cost_high (d := 2) (by decide)
    simp only [count,pow_one,one_div_pow,mul_one_div] at ht hu
    rw [mul_div_assoc]
    norm_num at ht
    linarith [mul_le_mul_of_nonneg_right (c.Qpow (by decide : 11 ≤ 50)) (sq_nonneg L),
      pow_pos hp 3]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans ?_
  unfold linkFee
  field_simp
  linarith [pow_le_pow_left₀ hn.le c.slow 2,sq_nonneg (s:ℝ)]

theorem parameters :
    Parameters k s (repairs L) (moments L) (Q L)
      (tolerance n) (floorHigh L) (precision L) (linkFee n L) := by
  have hn := c.np
  have hp := c.Lp
  exact ⟨c.qpos,c.moments_ok,c.floor_ok,c.t_le,c.lowerU,c.upperU,
    c.size_low,c.size_high,c.enough,by unfold linkFee; positivity,c.both,c.given⟩

end Large
end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
