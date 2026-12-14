module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Finite

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Any instantiation with positive demand pays for its ordinary tier.
The switched comparisons cannot make an arbitrarily large ordinary
failure rate free. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

namespace Criteria
variable {n h s k t r : ℕ} (b : Criteria n h s k t r) [NeZero k]
local notation "P" => charges b.Q b.R
local notation "M" => prices (arity k t) b.Q b.u
local notation "Θ" => scales b.q b.Q
local notation "ω" => weights (arity k t) b.σ b.u
local notation "ρ" => riskAtTier b.ρ b.ξ
include b

omit [NeZero k] in
lemma charge_pos (l : Tier) : 0 ≤ P l := by
  rcases l with _ | (_|_)
  · exact price_nn _
  · exact highPrice_nn _ _
  · exact highPrice_nn _ _

omit [NeZero k] in
lemma base_pos_at (l : Tier) : 0 < Θ l := by
  rcases l with _ | (_|_)
  · exact base_pos b.numbers.qp
  · exact base_pos b.numbers.high.order
  · exact base_pos b.numbers.high.order

omit [NeZero k] in
lemma mult_nn_at (l : Tier) : 0 ≤ ω l :=
  weights_nn _ b.numbers.high.pos.le (zero_le_one.trans b.numbers.coarse) _

omit [NeZero k] in
lemma risk_pos (l : Tier) : 0 ≤ ρ l := by
  have h₁ := b.support.rp true
  have h₂ := b.support.rp false
  have hx : 0 < b.ξ := pos_of_mul_pos_left
    (lt_of_lt_of_le (by have := b.support.signal true; positivity)
      b.support.unusual) b.support.small.le
  rcases l with _ | (_|_) <;> simp only [riskAtTier,tiers] <;> positivity

omit [NeZero k] in
lemma fee_sign (l : Tier) :
    0 ≤ ω l * witnessFee t (arity k t) s b.K (P l) (Θ l) (ρ l) := by
  have hp := b.charge_pos l
  have hc := b.mult_nn_at l
  have ht := b.base_pos_at l
  have hr := b.risk_pos l
  unfold witnessFee cost padFee
  positivity

lemma witness_necessary :
    (k:ℝ)*((t:ℝ)*((r:ℝ)*((20480*arity k t*b.σ)*
      witnessFee t (arity k t) s b.K (price b.R) (base b.q) (b.ρ false)))) < 1 := by
  have ht : 0 ≤ ∑ l, ω l * tripleFee (arity k t) s (P l) (M l) (Θ l) := by
    apply sum_nonneg
    intro l _
    have hp := b.charge_pos l
    have hq := FiveLog.Criteria.price_pos (Q := b.Q) (u := b.u) (arity k t) l
    have hc := b.mult_nn_at l
    have hθ := b.base_pos_at l
    unfold tripleFee cost
    positivity
  have hx := radius_pos b.numbers.qp (arity k t)
  have hw : 0 ≤ wallPrice (arity k t) := by
    have := budget_nn (arity k t)
    unfold wallPrice
    positivity
  have hm := b.numbers.mp
  have hτ := hm.trans_le b.numbers.mt
  have h4 : 0 ≤ ambientFee (arity k t) s b.q b.μ b.τ := by
    unfold ambientFee fourPrice quietFee cost; positivity
  have hh := single_le_sum (s := univ) (fun l _ => b.fee_sign l) (mem_univ none)
  have ho := sub_nonneg.mpr (opening_le t)
  refine lt_of_le_of_lt ?_ b.select
  unfold expense
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)) (by positivity)

lemma t_pos : 0 < t := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  by_contra! ht
  have hz := Nat.eq_zero_of_le_zero ht
  have hb := b.bottom
  subst t
  norm_num [tipWt] at hb
  linarith

omit [NeZero k] in
lemma price_one : 1 ≤ price b.R := by
  unfold price BranchingLists.rate
  norm_num
  nlinarith [sq_nonneg b.R]

lemma risk_required :
    (r:ℝ)*(b.σ*(b.ρ false/(s:ℝ)^2)) < 1 := by
  have hs : (0:ℝ) < s := by exact_mod_cast b.support.sp
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have ht : (1:ℝ) ≤ t := by exact_mod_cast b.t_pos
  have ha : (1:ℝ) ≤ arity k t := by exact_mod_cast arity_pos _ _
  have hp := b.support.rp false
  have hσ := b.support.small
  have hθ := base_pos b.numbers.qp
  have h₁ : b.ρ false/(s:ℝ)^2 ≤
      witnessFee t (arity k t) s b.K (price b.R) (base b.q) (b.ρ false) := by
    have hq : 1/(s:ℝ) ≤ 2/(s*base b.q) := by
      rw [div_le_div_iff₀ hs (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (base_le b.numbers.qp) hs.le]
    have hρ : b.ρ false ≤ ((t:ℝ)+2)*padFee (arity k t) s +
        (((t:ℝ)+2)*((b.K:ℝ)/s)+24*b.ρ false) := by
      have := padFee_nn (arity k t) s
      linarith [show 0 ≤ ((t:ℝ)+2)*padFee (arity k t) s by positivity,
        show 0 ≤ ((t:ℝ)+2)*((b.K:ℝ)/s) by positivity]
    have hn := price_nn b.R
    have := padFee_nn (arity k t) s
    unfold witnessFee cost
    rw [Nat.cast_ofNat, ← mul_one_div (b.ρ false), ← one_div_pow, mul_comm (b.ρ false)]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)))
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hq 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) b.price_one)) hρ hp.le (by positivity)
  have h₂ : b.σ ≤ 20480*arity k t*b.σ :=
    le_mul_of_one_le_left hσ.le (by linarith)
  refine le_trans (le_mul_of_one_le_left (by positivity) ht) ?_ |>.trans_lt b.witness_necessary
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_left (by
    have := le_trans (by positivity) h₃
    positivity) hk)
  gcongr

end Criteria
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
