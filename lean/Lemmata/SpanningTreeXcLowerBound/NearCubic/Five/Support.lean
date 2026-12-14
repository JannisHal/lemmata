module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Scale

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! There are s spare labels, independently of the request length. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open Filter
variable {n s k r : ℕ} {L : ℝ}
set_option exponentiation.threshold 2500
namespace Large
variable (c : Large n s k L)
include c

lemma padded : 2*(bulk n L*(4*(4*k-3))+(4*(4*k-3))) ≤ s := by
  have hi : 4*k-3 ≤ bulk n L*(4*k-3) := Nat.le_mul_of_pos_left _ c.dpos
  have hs := c.slo
  have hd := c.bulk_size
  rw [Nat.mul_assoc] at hd
  rw [Nat.mul_left_comm (bulk n L) 4]
  omega

lemma budget_ok (hr : (r:ℝ) ≤ goal n L) :
    (r:ℝ)*(2*(repairs L:ℝ)^2) ≤ ((3*s-2*s:ℕ):ℝ)*loadMax n L := by
  have hn := c.np
  have hp := c.Lp
  have ht : 0 ≤ goal n L := by unfold goal; positivity
  rw [show 3*s-2*s=s by omega]
  refine (mul_le_mul hr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) c.Kle 2) (by norm_num)) (by positivity) ht).trans ?_
  unfold goal loadMax
  field_simp
  linarith [c.slow,c.sp]

lemma rare_ok (hr : (r:ℝ) ≤ goal n L) :
    (r:ℝ)*((3*s:ℕ):ℝ)*rare n < tiny n := by
  have hn := c.np
  have hn' : (1:ℝ) < n := by linarith [c.nbig]
  have hh : ((3*s:ℕ):ℝ) ≤ n := by exact_mod_cast (show 3*s ≤ n by have := c.shi; omega)
  unfold rare tiny
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul (hr.trans c.goal_le) hh
    (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ 1/(n:ℝ)^2000)) ?_
  rw [← pow_succ,mul_one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_lt_pow_right₀ hn' (by decide)

theorem conditions (hr : (r:ℝ) ≤ goal n L) :
    Conditions n (3*s) r s (4*k-3) (bulk n L) (repairs L)
      (loadMax n L) (rare n) (riskLimit n L) (tiny n) := by
  have hp := c.Lp
  have hn := c.np
  exact ⟨by omega,le_rfl,c.budget_ok hr,c.rare_ok hr,
    by unfold loadMax; positivity,c.dpos,c.spos,c.padded,by unfold rare; positivity,
    c.risk_pos,c.repair_price,c.repair_tail⟩

lemma owner_ok :
    7/8 + padFee (4*k-3) s + 64*linkFee n L*loadMax n L ≤ 15/16 := by
  have hp := c.Lp
  have hn := c.np
  have hs := c.sp
  have hh : padFee (4*k-3) s ≤ 1/64 := by
    have he : ((4*k-3:ℕ):ℝ) ≤ 4*k := by exact_mod_cast Nat.sub_le (4*k) 3
    rw [padFee,div_le_iff₀ hs]
    have hk : (1:ℝ) ≤ k := by exact_mod_cast c.kpos
    nlinarith [c.room]
  have h₁ : 64*linkFee n L * loadMax n L ≤ 1/64 := by
    unfold linkFee loadMax
    field_simp
    norm_num
  linarith

lemma additive (hr : (r:ℝ) ≤ goal n L) :
    r * (4*n*k*tolerance n) ≤ (1:ℝ)/4 := by
  have hn := c.np
  have hk : (k:ℝ) ≤ n := by
    have := c.fits
    have := c.shi
    exact_mod_cast (show k ≤ n by omega)
  unfold tolerance
  refine (mul_le_mul (hr.trans c.goal_le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity))
      (by positivity)) (by positivity) (by positivity)).trans ?_
  field_simp
  linarith [pow_le_pow_right₀ c.n1 (by decide : 1 ≤ 495), c.nbig]

end Large
end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
