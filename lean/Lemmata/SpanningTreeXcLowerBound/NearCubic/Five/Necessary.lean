module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.XC

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Elementary necessary conditions for the new sufficient test.
The old seven-log test is not used. In particular, the last tier alone
limits how far the nominal risk may be inflated. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

namespace Criteria
variable {n h s k r : ℕ} (b : Criteria n h s k r)
local notation "P" => prices k b.Q b.u
local notation "Θ" => scales b.q b.Q
local notation "ω" => weights k b.σ b.u

lemma price_pos {Q : ℕ} {u : ℝ} (k : ℕ) (t : Tier) : 0 ≤ prices k Q u t := by
  rcases t with _ | (_|_)
  · exact budget_nn _
  · exact highPrice_nn _ _
  · exact highPrice_nn _ _

lemma unit_high (Q : ℕ) (u : ℝ) : 1 ≤ highPrice Q u := by
  have h (t : ℝ) : 1 ≤ toll Q t := le_add_of_nonneg_right (by unfold jump; positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (h 1)) (h u)

include b

lemma base_pos_at (t : Tier) : 0 < Θ t := by
  rcases t with _ | (_|_)
  · exact base_pos b.numbers.qp
  · exact base_pos b.numbers.high.order
  · exact base_pos b.numbers.high.order

lemma mult_nn_at (t : Tier) : 0 ≤ ω t :=
  weights_nn _ b.numbers.high.pos.le (zero_le_one.trans b.numbers.coarse) _

lemma fee_sign (t : Tier) :
    0 ≤ ω t * witnessFee s b.K (P t) (Θ t) b.ρ := by
  have hp := price_pos (Q := b.Q) (u := b.u) k t
  have hc := b.mult_nn_at t
  have ht := b.base_pos_at t
  have hr := b.support.rp
  unfold witnessFee cost
  positivity

lemma two_terms [NeZero k] :
    (k:ℝ)*((r:ℝ)*witnessFee s b.K (highPrice b.Q b.u) (base b.Q) b.ρ) +
      (2*s:ℝ)*(15/16)^k < 1 := by
  have ht : 0 ≤ ∑ t, ω t * tripleFee k s (P t) (Θ t) := by
    apply sum_nonneg
    intro t _
    have hp := price_pos (Q := b.Q) (u := b.u) k t
    have hc := b.mult_nn_at t
    have hθ := b.base_pos_at t
    unfold tripleFee cost
    positivity
  have hx := radius_pos b.numbers.qp k
  have hw : 0 ≤ wallPrice k := by have := budget_nn k; unfold wallPrice; positivity
  have h4 : 0 ≤ fourPrice (wallPrice k) (radius b.q k) s (4*k) := by
    unfold fourPrice cost; positivity
  have hh := single_le_sum (s := univ) (fun t _ => b.fee_sign t) (mem_univ (some false))
  have hsub : witnessFee s b.K (highPrice b.Q b.u) (base b.Q) b.ρ ≤
      ∑ t, ω t * witnessFee s b.K (P t) (Θ t) b.ρ := by
    change 1 * witnessFee s b.K (highPrice b.Q b.u) (base b.Q) b.ρ ≤ _ at hh
    rwa [one_mul] at hh
  refine lt_of_le_of_lt ?_ b.select
  unfold expense
  refine add_le_add (le_add_of_nonneg_of_le (by positivity) ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le
    (mul_nonneg (by norm_num) (padFee_nn _ _))
    (mul_le_mul_of_nonneg_left hsub (by positivity))) (by positivity)

lemma no_owner [NeZero k] : (2*s:ℝ)*(15/16)^k < 1 := by
  have hp := highPrice_nn b.Q b.u
  have hr := b.support.rp
  have ht := base_pos b.numbers.high.order
  exact lt_of_le_of_lt (le_add_of_nonneg_left (by unfold witnessFee cost; positivity)) b.two_terms

lemma branch [NeZero k] : 15*log (2*s:ℝ) < k := by
  have hp := b.support.layer
  have h' := log_lt_log (by positivity) b.no_owner
  rw [log_mul (by positivity) (by positivity), log_pow, log_one] at h'
  have hl : -(1:ℝ)/15 ≤ log (15/16) := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 16/15 by norm_num)
    rw [show (15/16:ℝ) = (16/15)⁻¹ by norm_num,log_inv]
    linarith
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]

lemma s_small [NeZero k] : (s:ℝ) ≤ 2^k := by
  have hs := b.support.layer
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (by norm_num : (1/2:ℝ) ≤ 15/16) k) (Nat.cast_nonneg (α := ℝ) s)
  rw [one_div,inv_pow,← div_eq_mul_inv] at h1
  apply (div_le_one (by positivity : 0 < (2:ℝ)^k)).mp
  linarith [b.no_owner]

lemma risk_hi [NeZero k] (hr : 0 < r) : b.ρ ≤ (s:ℝ)^2 := by
  have hs : (0:ℝ) < s := by exact_mod_cast b.support.layer
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp := b.support.rp
  have hθ := base_pos b.numbers.high.order
  have h₁ : b.ρ/(s:ℝ)^2 ≤ witnessFee s b.K (highPrice b.Q b.u) (base b.Q) b.ρ := by
    have ht : 1/(s:ℝ) ≤ 2/(s*base b.Q) := by
      rw [div_le_div_iff₀ hs (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (base_le b.numbers.high.order) hs.le]
    have hρ : b.ρ ≤ (b.K:ℝ)/s+24*b.ρ := by
      linarith [show 0 ≤ (b.K:ℝ)/s by positivity]
    unfold witnessFee cost
    rw [Nat.cast_ofNat, ← mul_one_div b.ρ, ← one_div_pow, mul_comm b.ρ]
    refine le_trans ?_ (le_mul_of_one_le_left (by have := highPrice_nn b.Q b.u; positivity)
      (by norm_num : (1:ℝ) ≤ 64))
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) ht 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (unit_high _ _))) hρ hp.le
      (mul_nonneg (highPrice_nn _ _) (sq_nonneg _))
  have h₂ := le_trans h₁ (le_mul_of_one_le_left (le_trans (by positivity) h₁) hr')
  have h₃ := le_trans h₂ (le_mul_of_one_le_left (le_trans (by positivity) h₂) hk)
  exact (div_le_one (pow_pos hs 2)).mp (h₃.trans
    ((le_add_of_nonneg_right (by positivity)).trans b.two_terms.le))

end Criteria
end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
