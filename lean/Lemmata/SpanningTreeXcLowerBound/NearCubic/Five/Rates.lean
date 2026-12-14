module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Support

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Counts at degrees one through three. Multiplying the counts by
the error prices makes their sum at most a constant times L squared. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open Filter
variable {n s k r : ℕ} {L : ℝ}
set_option exponentiation.threshold 2500
variable {m : ℕ} {u : ℝ}

def count (P θ : ℝ) (m : ℕ) := P * (1/θ)^m

lemma count_nn {P θ : ℝ} (hp : 0 ≤ P) (ht : 0 < θ) (d : ℕ) :
    0 ≤ count P θ d := by unfold count; positivity

lemma toll_le (hm : 0 < m) (hu : 1 ≤ u) : toll m u ≤ 10^9 * (m:ℝ)^2 * u^2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm')
    (one_le_pow₀ (n := 2) hu)
  unfold toll jump
  linarith

lemma price_le (hm : 0 < m) (hu : 1 ≤ u) :
    highPrice m u ≤ 10^36 * (m:ℝ)^8 * u^2 := by
  have ht := toll_nn m 1
  refine (mul_le_mul (pow_le_pow_left₀ ht (toll_le hm le_rfl) 3) (toll_le hm hu)
    (toll_nn _ _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma high_count (hm : 0 < m) (hu : 1 ≤ u) {d : ℕ} (hd : d ≤ 3) :
    count (highPrice m u) (base m) d ≤ 10^40 * (m:ℝ)^11 * u^2 := by
  have hp := base_pos hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : 1/base m = 8*(m:ℝ) := by rw [scalar_eq,one_div,one_div,inv_inv]
  unfold count
  rw [he]
  refine (mul_le_mul (price_le hm hu) (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 8*m) hd)
    (by positivity) (by positivity)).trans ?_
  linarith [show (0:ℝ) ≤ (m:ℝ)^11*u^2 by positivity]

namespace Large
variable (c : Large n s k L)
include c

lemma cost_low {d : ℕ} (hd : d ≤ 3) :
    count (LinearLayer.budget k) (base (moments L)) d ≤ 10^52 * L^(2+d) := by
  have hp := c.Lp
  have ht := c.tp
  unfold count
  refine (mul_le_mul c.budget_upper
    (pow_le_pow_left₀ (by positivity) c.inv_t d) (by positivity) (by positivity)).trans ?_
  rw [mul_pow,pow_add]
  have hh : ((10:ℝ)^4)^d ≤ (10^4)^3 := pow_le_pow_right₀ (by norm_num) hd
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ L^2*L^d by positivity)]

lemma cost_high {d : ℕ} (hd : d ≤ 3) :
    count (highPrice (Q L) (fine k)) (base (Q L)) d ≤ 10^47 * (Q L:ℝ)^11 * L^2 := by
  have : NeZero k := ⟨c.kpos.ne'⟩
  have hu : fine k ≤ 1010 * L := by unfold fine; linarith [c.khi]
  refine (high_count c.Qpos (fine_one k) hd).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold fine; positivity) hu 2) (by positivity)).trans ?_
  linarith [show 0 ≤ (Q L:ℝ)^11*L^2 by positivity]

lemma cost_coarse {d : ℕ} (hd : d ≤ 3) :
    count (highPrice (Q L) (precision L)) (base (Q L)) d ≤ 10^40 * L^2 := by
  refine (high_count c.Qpos c.lowerU hd).trans ?_
  rw [precision,← pow_mul,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left
    ((c.Qpow (by decide)).trans (le_self_pow₀ c.L1 (by decide))) (by positivity)

lemma count_sum {d : ℕ} (hd : d ≤ 3) :
    (∑ t, weights k (floorHigh L) (precision L) t *
      count (prices k (Q L) (precision L) t) (scales (moments L) (Q L) t) d)
      ≤ 10^61 * L^2 := by
  have hp := c.Lp
  have hq := c.Qp
  have hv : 0 ≤ floorHigh L := by unfold floorHigh; positivity
  have hu : 0 < precision L := by unfold precision; positivity
  have h₀ : 20480*(k:ℝ)*floorHigh L * count (LinearLayer.budget k) (base (moments L)) d
      ≤ 10^59 * L^2 := by
    have hl : 0 ≤ count (LinearLayer.budget k) (base (moments L)) d :=
      count_nn (budget_nn _) c.tp _
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c.L1
      (show 2+d ≤ 5 by omega)) (show (0:ℝ) ≤ 10^52 by positivity)
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.khi (by norm_num)) hv)
      ((c.cost_low hd).trans hh) hl (by positivity)).trans ?_
    unfold floorHigh
    field_simp
    linarith [one_le_pow₀ (n := 6) c.L1]
  have h₁ : 288 * (1/precision L) *
      count (highPrice (Q L) (fine k)) (base (Q L)) d ≤ 10^51 * L^2 := by
    refine (mul_le_mul_of_nonneg_left (c.cost_high hd) (by positivity)).trans ?_
    unfold precision
    field_simp
    linarith [one_le_pow₀ (n := 3) c.Q1]
  rw [tier_sum]
  simp only [prices,scales,weights,tiers,one_mul]
  linarith [c.cost_coarse hd,sq_nonneg L]

end Large
end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
