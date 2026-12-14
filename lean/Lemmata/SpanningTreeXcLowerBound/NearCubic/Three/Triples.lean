module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Counts

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Sum the costs for arbitrary edges and for the much smaller family
of neighborhoods separately. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

open Filter
variable {n s k t r : ℕ} {L a : ℝ}
set_option exponentiation.threshold 6000

lemma triple_sum (m s : ℕ) (c P Q θ : Tier → ℝ) :
    (∑ l, c l * tripleFee m s (P l) (Q l) (θ l)) =
      (∑ l, c l * count (P l) (θ l) 3) * ((m:ℝ)^2*(3/s)^3) +
      (∑ l, c l * count (Q l) (θ l) 3) * ((m:ℝ)*(6/s)^3) := by
  rw [sum_mul,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun l _ => by
    rw [tripleFee,scale_cost,scale_cost]
    push_cast
    ring

namespace Regime
variable (c : Regime n s k t L a)
include c
local notation "P" => charges (Q L) ratio
local notation "M" => prices (arity k t) (Q L) (precise a)
local notation "Θ" => scales (moments L) (Q L)
local notation "ω" => weights (arity k t) (floorHigh L) (precise a)
local notation "ρ" => riskAtTier (risk n a) (minority L)

lemma inverse6 : 6/(s:ℝ) ≤ 96/n := by
  rw [div_le_div_iff₀ c.old.sp c.old.np]
  linarith [c.old.slow]

lemma triples (hr : (r:ℝ) ≤ goal n L) :
    (r:ℝ)*(∑ l, ω l * tripleFee (arity k t) s (P l) (M l) (Θ l)) ≤ 1/8 := by
  have hn := c.old.np
  have ha := c.ap
  have hp := c.old.Lp
  rw [triple_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (c.weighted_pairs (by decide : 3 ≤ 3)) (by positivity))
    (mul_le_mul_of_nonneg_right c.weighted_wedges (by positivity))) (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ goal n L * (a^2 * ((a^55)^2 * (48/(n:ℝ))^3) + a^89*(a^55*(96/(n:ℝ))^3)) := by
      have hw := c.width_hi
      have h3 := c.old.inv_three
      have h6 := c.inverse6
      have ht : 0 ≤ goal n L := by unfold goal; positivity
      gcongr
    _ ≤ _ := by
      unfold goal
      rw [← c.power]
      field_simp
      linarith [pow_le_pow_right₀ c.a1 (by decide : 32 ≤ 38),one_le_pow₀ (n := 38) c.a1]

lemma cost_nonneg (l : Tier) : 0 ≤ ω l * count (P l) (Θ l) 2 := by
  have ht : 0 < Θ l := by
    rcases l with _ | (_|_)
    · exact c.old.tp
    · exact base_pos c.old.Qpos
    · exact base_pos c.old.Qpos
  have hc := c.old.floor_ok.pos
  have hp : 0 ≤ P l := by
    rcases l with _ | (_|_)
    · exact price_nn _
    · exact highPrice_nn _ _
    · exact highPrice_nn _ _
  exact mul_nonneg (weights_nn _ hc.le (zero_le_one.trans c.u1) _) (count_nn hp ht _)

lemma risk_hi :
    risk n a true + minority L * risk n a false ≤ 2*a^60/n := by
  have ha := c.ap
  have hn := c.old.np
  rw [show risk n a true = a^60/n from rfl,show risk n a false = a^110/n from rfl,
    minority,← c.power]
  field_simp
  linarith [one_le_pow₀ (n := 1950) c.a1]

lemma weighted_risk :
    (∑ l, ω l * count (P l) (Θ l) 2 * ρ l) ≤ 3*a^62/n := by
  have ha := c.ap
  have hn := c.old.np
  let z := fun l => ω l * count (P l) (Θ l) 2
  have hh : z (some true) + z (some false) ≤ a^2 := by
    have he : (∑ l, z l) ≤ a^2 := c.weighted_pairs (by decide)
    rw [tier_sum] at he
    exact le_trans (le_add_of_nonneg_left (c.cost_nonneg none)) he
  have hl : z none * ρ none ≤ 1/n := by
    change z none * (a^110/(n:ℝ)) ≤ _
    have hz : z none ≤ 1/a^200 := c.weighted_low (by decide)
    refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans ?_
    field_simp
    exact one_le_pow₀ c.a1
  have hρ : ρ (some true) ≤ 2*a^60/n := c.risk_hi
  have hρ' : 0 ≤ ρ (some true) :=
    add_nonneg (div_nonneg (pow_nonneg ha.le _) hn.le)
      (mul_nonneg (by have := c.old.Lp; unfold minority; positivity)
        (div_nonneg (pow_nonneg ha.le _) hn.le))
  rw [tier_sum]
  change z none * ρ none + (z (some true)*ρ (some true) + z (some false)*ρ (some true)) ≤ _
  rw [← add_mul]
  refine (add_le_add hl (mul_le_mul hh hρ hρ' (sq_nonneg a))).trans ?_
  field_simp
  linarith [one_le_pow₀ (n := 62) c.a1]

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
