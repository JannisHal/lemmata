module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Wall

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Sum of all costs. The large power of the iterated logarithm is
paid inside the weights and does not appear in the final bound. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open Filter
variable {n s k r : ℕ} {L : ℝ}
set_option exponentiation.threshold 2500

lemma triple_sum (k s : ℕ) (c P θ : Tier → ℝ) :
    (∑ t, c t * tripleFee k s (P t) (θ t)) =
      (∑ t, c t * count (P t) (θ t) 3) * (12*(k:ℝ)^2*(3/s)^3) := by
  rw [sum_mul]
  exact sum_congr rfl fun t _ => by rw [tripleFee,triple_eq]; ring

lemma witness_sum (s K : ℕ) (c P θ : Tier → ℝ) (ρ : ℝ) :
    (∑ t, c t * witnessFee s K (P t) (θ t) ρ) =
      (∑ t, c t * count (P t) (θ t) 2) * (64*(2/(s:ℝ))^2 * ((K:ℝ)/s+24*ρ)) := by
  rw [sum_mul]
  exact sum_congr rfl fun t _ => by rw [witnessFee,pair_eq]; ring

namespace Large
variable (c : Large n s k L)
include c

lemma inv_three : 3/(s:ℝ) ≤ 48/n := by
  rw [div_le_div_iff₀ c.sp c.np]
  linarith [c.slow]

lemma inv_two : 2/(s:ℝ) ≤ 32/n := by
  rw [div_le_div_iff₀ c.sp c.np]
  linarith [c.slow]

lemma danger : (repairs L:ℝ)/s+24*riskLimit n L ≤ 10^16*L^2/n := by
  have hp := c.Lp
  have hn := c.np
  have hh : 1/(s:ℝ) ≤ 16/n := by rw [div_le_div_iff₀ c.sp c.np]; linarith [c.slow]
  rw [← mul_one_div (repairs L:ℝ)]
  refine (add_le_add (mul_le_mul c.Kle hh (by positivity) (by positivity)) le_rfl).trans ?_
  unfold riskLimit
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  nlinarith [c.L1]

variable (hr : (r:ℝ) ≤ goal n L)
include hr

lemma triples :
    (r:ℝ)*(∑ t, weights k (floorHigh L) (precision L) t *
      tripleFee k s (prices k (Q L) (precision L) t) (scales (moments L) (Q L) t)) ≤ 1/8 := by
  have hp := c.Lp
  have hn := c.np
  have hs := c.sp
  have ht : 0 ≤ goal n L := by unfold goal; positivity
  rw [triple_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (c.count_sum (by decide : 3 ≤ 3)) (by positivity))
    (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ goal n L * (10^61 * L^2 * (12 * (101*L)^2 * (48/(n:ℝ))^3)) := by
      have hk := c.khi
      have hi := c.inv_three
      gcongr
    _ ≤ _ := by
      unfold goal
      field_simp
      linarith [c.L1]

lemma witnesses :
    (k:ℝ)*((r:ℝ)*(∑ t, weights k (floorHigh L) (precision L) t *
      witnessFee s (repairs L) (prices k (Q L) (precision L) t)
        (scales (moments L) (Q L) t) (riskLimit n L))) ≤ 1/8 := by
  have hp := c.Lp
  have hn := c.np
  have hs := c.sp
  have ht : 0 ≤ goal n L := by unfold goal; positivity
  have hρ := c.risk_pos
  rw [witness_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (c.count_sum (by decide : 2 ≤ 3)) (by positivity))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ 101*L * (goal n L * (10^61 * L^2 * (64 * (32/(n:ℝ))^2 * (10^16*L^2/n)))) := by
      have hk := c.khi
      have hi := c.inv_two
      have hh := c.danger
      gcongr
    _ ≤ _ := by
      unfold goal
      field_simp
      norm_num

lemma expense_ok :
    expense k r s (repairs L) (weights k (floorHigh L) (precision L))
      (prices k (Q L) (precision L)) (scales (moments L) (Q L))
      (wallPrice k) (radius (moments L) k) (riskLimit n L) < 1 := by
  unfold expense
  linarith [c.collisions,c.wall_all hr,c.triples hr,c.pad_pay,c.witnesses hr,c.no_owner]

def criteria : Criteria n (3*s) s k r where
  q := moments L
  Q := Q L
  d := bulk n L
  K := repairs L
  δ := loadMax n L
  γ := rare n
  ρ := riskLimit n L
  ν := tiny n
  τ := tolerance n
  σ := floorHigh L
  u := precision L
  η := linkFee n L
  size := by exact_mod_cast c.np
  support := c.conditions hr
  numbers := c.parameters
  tall := c.tall
  small := c.mask_ok
  load := c.owner_ok
  select := c.expense_ok hr
  error := c.additive hr

end Large
end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
