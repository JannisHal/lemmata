module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Owners

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The union of all auxiliary lists is charged at degree four. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open Filter
variable {n s k r : ℕ} {L : ℝ}
set_option exponentiation.threshold 2500

lemma rescale_four {P Z : ℝ} (hp : 0 ≤ P) (hz : 1 ≤ Z) (θ : ℝ) (b h : ℕ) :
    fourPrice (Z*P) θ b h ≤ 16*Z^4*fourPrice P θ (2*b) h := by
  have hi : cost (Z*P) θ b h 4 = 16*Z*cost P θ (2*b) h 4 := by
    unfold cost
    push_cast
    ring
  have he : cost ((3*(Z*P)/θ^3)^4) 1 b h 4 =
      16*Z^4*cost ((3*P/θ^3)^4) 1 (2*b) h 4 := by
    unfold cost
    push_cast
    simp only [mul_one]
    ring
  rw [fourPrice,fourPrice,hi,he,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by decide)) (by norm_num))
    (mul_nonneg hp (by positivity))) le_rfl

namespace Large
variable (c : Large n s k L)
include c

lemma collisions : (4*k:ℝ)*((4*k:ℝ)/s) ≤ 1/8 := by
  rw [← mul_div_assoc,div_le_iff₀ c.sp]
  linarith [c.room,sq_nonneg (k:ℝ)]

lemma pad_pay : (k:ℝ)*(2*padFee (4*k-3) s) ≤ 1/8 := by
  have he : ((4*k-3:ℕ):ℝ) ≤ 4*k := by exact_mod_cast Nat.sub_le (4*k) 3
  rw [padFee,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ c.sp]
  linarith [mul_le_mul_of_nonneg_left he c.kp.le,c.room,sq_nonneg (k:ℝ)]

lemma no_owner : (2*s:ℝ)*(15/16)^k ≤ 1/8 := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using c.toScale.no_owner

lemma wall_all (hr : (r:ℝ) ≤ goal n L) :
    (r:ℝ)*fourPrice (wallPrice k) (radius (moments L) k) s (4*k) ≤ 1/8 := by
  have hn := c.np
  have hp := c.Lp
  have hk : (k:ℝ)+3 ≤ 104*L := by linarith [c.khi,c.L1]
  have ht := c.xp
  have hb := budget_nn k
  have htgt : 0 ≤ goal n L := by unfold goal; positivity
  have h4 : 0 ≤ cost4 s k L := by unfold cost4 fourPrice cost; positivity
  have hh : fourPrice (wallPrice k) (radius (moments L) k) s (4*k) ≤
      16*((k:ℝ)+3)^4*cost4 s k L :=
    rescale_four (by positivity) (by linarith [c.kp]) _ _ _
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul hr (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 4) (by norm_num))
    c.four_le h4 (by positivity)) (by positivity) htgt).trans ?_
  unfold goal
  field_simp
  linarith [c.dom (x := 10^220) (by norm_num) (by decide : 47 ≤ 50),pow_pos hp 47]

end Large
end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
