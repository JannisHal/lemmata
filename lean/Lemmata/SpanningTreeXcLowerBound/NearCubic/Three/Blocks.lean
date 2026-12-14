module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Geometry

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Sizes of the repair windows and the two choices for the failure
rate. Only the cost of a common label uses the large repair bound. -/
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

lemma dlo : (n:ℝ) ≤ (chunk n a:ℝ) * (2*a^57) := by
  have hp := c.ap
  have hh := c.ample (x := 2) (by norm_num) (by decide : 57 < 5000)
  have he := (div_lt_iff₀ (by positivity : 0 < a^57)).mp (Nat.lt_floor_add_one ((n:ℝ)/a^57))
  unfold chunk
  linarith

lemma dhi : (chunk n a:ℝ) * a^57 ≤ n :=
  (le_div_iff₀ (by have := c.ap; positivity)).mp (Nat.floor_le (by have := c.ap; positivity))

lemma dp : (0:ℝ) < chunk n a := by
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn (pow_pos c.ap 57).le,c.dlo,c.old.np]

lemma dpos : 0 < chunk n a := by exact_mod_cast c.dp

lemma room :
    2*(chunk n a*(4*arity k t)+(4*arity k t)) ≤ s := by
  have hp := c.ap
  have hl : 256*(arity k t:ℝ) ≤ a^57 :=
    (mul_le_mul_of_nonneg_left c.width_hi (by norm_num)).trans (c.bump (by norm_num) (by decide))
  have he : (256:ℝ)*chunk n a*arity k t ≤ n := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (chunk n a)),c.dhi]
  have hh : 256*chunk n a*arity k t ≤ n := by exact_mod_cast he
  have ht : arity k t ≤ chunk n a*arity k t := Nat.le_mul_of_pos_left _ c.dpos
  have hs := c.old.slo
  rw [Nat.mul_assoc] at hh
  rw [Nat.mul_left_comm (chunk n a) 4]
  omega

lemma per_chunk {x y : ℝ} (hx : 0 ≤ x) (h : 32*x*a^57 ≤ y) :
    x / (chunk n a:ℝ) ≤ y / n / 16 := by
  have hn := c.old.np
  have hd := c.dp
  field_simp
  linarith [mul_le_mul_of_nonneg_left c.dlo hx,mul_le_mul_of_nonneg_left h hd.le]

lemma Kbound : (repairs L:ℝ) ≤ a^51 :=
  c.old.Kle.trans (by rw [← c.power]; exact c.bump (by norm_num) (by decide))

lemma repair_price (i : Bool) :
    (lengths L i:ℝ)/(chunk n a:ℝ) ≤ risk n a i/16 := by
  have hp := c.ap
  cases i
  · apply c.per_chunk (Nat.cast_nonneg _)
    change 32*(repairs L:ℝ)*a^57 ≤ a^110
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.Kbound (by norm_num))
      (by positivity)).trans ?_
    rw [mul_assoc,← pow_add]
    exact c.bump (by norm_num) (by decide)
  · apply c.per_chunk (Nat.cast_nonneg _)
    change 32*(Q L:ℝ)*a^57 ≤ a^60
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.Qle (by norm_num))
      (by positivity)).trans ?_
    rw [mul_assoc,← pow_succ']
    exact c.bump (by norm_num) (by decide)

lemma low_tail : (1/2:ℝ)^repairs L ≤ 1/(n:ℝ)^4000 := by
  have ht := Nat.le_ceil (10000*L)
  let y := ⌈4000*L⌉₊
  have hp := c.old.Lp
  have ht' : (4000:ℝ)*L ≤ y := Nat.le_ceil _
  have ht'' : (y:ℝ) < 4000*L+1 := Nat.ceil_lt_add_one (by positivity)
  have he : 2*y ≤ repairs L := by
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold repairs
    push_cast
    linarith [c.old.big]
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (pow_pos c.old.np _)
  refine le_trans (c.old.four_lower 4000 y (by simpa using ht')) ?_
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) he

lemma trigger_low (i : Bool) : 1/(n:ℝ)^2000 ≤ trigger n L i := by
  cases i
  · exact le_rfl
  · have hh : L ≤ (n:ℝ) := c.power.ge.trans (c.below_n (by decide))
    exact one_div_le_one_div_of_le (pow_pos c.old.Lp _)
      ((pow_le_pow_left₀ c.old.Lp.le hh 100).trans (pow_le_pow_right₀ c.old.n1 (by decide)))

lemma rate_lower (i : Bool) : 1/(n:ℝ) ≤ risk n a i := by
  cases i <;> simp only [risk,ite_false,ite_true,Bool.false_eq_true] <;>
    exact div_le_div_of_nonneg_right (one_le_pow₀ c.a1) (Nat.cast_nonneg _)

lemma tails (i : Bool) :
    (n+1:ℝ)*(1/2)^repairs L ≤ trigger n L i*risk n a i/16 := by
  have hn := c.old.np
  have hh := mul_le_mul (c.trigger_low i) (c.rate_lower i) (by positivity)
    (le_trans (by positivity) (c.trigger_low i))
  refine (mul_le_mul (show (n+1:ℝ) ≤ 2*n by linarith [c.old.n1]) c.low_tail
    (by positivity) (by positivity)).trans
    (le_trans ?_ (div_le_div_of_nonneg_right hh (by norm_num)))
  field_simp
  linarith [pow_le_pow_right₀ c.old.n1 (by decide : 1 ≤ 1998),c.old.nbig]

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
