module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Triples

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The repair and placement costs use the constant-precision pair
counts in both support banks. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

open Filter
variable {n s k t r : ℕ} {L a : ℝ}
set_option exponentiation.threshold 6000

def pad_cost (t m s K : ℕ) :=
  ((t:ℝ)+2)*padFee m s + ((t:ℝ)+2)*((K:ℝ)/s)

lemma witness_sum (t m s K : ℕ) (c P θ ρ : Tier → ℝ) :
    (∑ l, c l * witnessFee t m s K (P l) (θ l) (ρ l)) =
      8^(t+2)*(2/(s:ℝ))^2 *
      ((∑ l, c l * count (P l) (θ l) 2) * pad_cost t m s K +
        24*(∑ l, c l * count (P l) (θ l) 2 * ρ l)) := by
  rw [sum_mul,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun l _ => by
    rw [witnessFee,pair_eq,pad_cost]
    ring

namespace Regime
variable (c : Regime n s k t L a)
include c
local notation "P" => charges (Q L) ratio
local notation "M" => prices (arity k t) (Q L) (precise a)
local notation "Θ" => scales (moments L) (Q L)
local notation "ω" => weights (arity k t) (floorHigh L) (precise a)
local notation "riskVec" => riskAtTier (risk n a) (minority L)

lemma pad_bound : pad_cost t (arity k t) s (repairs L) ≤ a^57/n := by
  have ha := c.ap
  have hs := c.old.sp
  have hn := c.old.np
  have ht : (t:ℝ)+2 ≤ a := by linarith [c.tsmall]
  have hh : (repairs L:ℝ) ≤ a^55 := c.Kbound.trans (pow_le_pow_right₀ c.a1 (by decide))
  rw [pad_cost,padFee]
  refine (add_le_add
    (mul_le_mul ht (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left c.width_hi (by norm_num)) hs.le) (by positivity) ha.le)
    (mul_le_mul ht (div_le_div_of_nonneg_right hh hs.le) (by positivity) ha.le)).trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_right (c.num (x := 144) (by norm_num)) hs.le,c.old.slow]

lemma witness_total :
    (∑ l, ω l * witnessFee t (arity k t) s (repairs L) (P l) (Θ l) (riskVec l)) ≤
      a^66/(n:ℝ)^3 := by
  have ha := c.ap
  have hn := c.old.np
  have hc : 0 ≤ pad_cost t (arity k t) s (repairs L) := by unfold pad_cost padFee; positivity
  rw [witness_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (c.weighted_pairs (by decide : 2 ≤ 3)) c.pad_bound hc (sq_nonneg _))
    (mul_le_mul_of_nonneg_left c.weighted_risk (by norm_num))) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul c.inflation
    (pow_le_pow_left₀ (by positivity) c.old.inv_two 2) (by positivity) (by positivity))
    (by positivity)).trans ?_
  field_simp
  linarith [c.bump (x := 10^6) (by norm_num) (by decide : 3 < 4),one_le_pow₀ (n := 3) c.a1]

lemma witnesses (hr : (r:ℝ) ≤ goal n L) :
    (k:ℝ)*((t:ℝ)*((r:ℝ)*(∑ l, ω l *
      witnessFee t (arity k t) s (repairs L) (P l) (Θ l) (riskVec l)))) ≤ 1/8 := by
  have ha := c.ap
  have hn := c.old.np
  have hp := c.old.Lp
  have ht : (t:ℝ) ≤ a := by linarith [c.tsmall]
  have hg : 0 ≤ goal n L := by unfold goal; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left c.witness_total (Nat.cast_nonneg (α := ℝ) r))
    (Nat.cast_nonneg (α := ℝ) t)) (Nat.cast_nonneg (α := ℝ) k)).trans ?_
  calc
    _ ≤ (2*a^54)*(a*(goal n L*(a^66/(n:ℝ)^3))) := by have := c.khi; gcongr
    _ ≤ _ := by
      unfold goal
      rw [← c.power]
      field_simp
      linarith [one_le_pow₀ (n := 29) c.a1]

theorem expense_ok (hr : (r:ℝ) ≤ goal n L) :
    expense k t r s (repairs L) ω P M Θ
      (ambientFee (arity k t) s (moments L) (tiny n) (tolerance n)) (minority L) (risk n a) < 1 := by
  unfold expense
  linarith [c.collision,c.auxiliary_cost hr,c.triples hr,c.witnesses hr,c.no_owner]

def criteria (hr : (r:ℝ) ≤ goal n L) : Criteria n (3*s) s k t r where
  q := moments L
  Q := Q L
  d := chunk n a
  K := repairs L
  b := lengths L
  δ := maximumLoad n L
  γ := trigger n L
  ρ := risk n a
  ν := signal n L
  τ := tolerance n
  μ := tiny n
  σ := floorHigh L
  ξ := minority L
  R := ratio
  u := precise a
  η := levelFee n L
  size := by exact_mod_cast c.old.np
  support := c.safety hr
  numbers := c.parameters
  tall := c.tall
  bottom := c.under_tip
  load := c.owner_ok
  select := c.expense_ok hr
  error := c.additive hr

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
