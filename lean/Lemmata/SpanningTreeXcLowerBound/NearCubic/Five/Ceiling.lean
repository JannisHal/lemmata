module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Necessary

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Sharp power of the logarithm for the new sufficient conditions.
The obstruction is the combination of pruning with the charge on owners.
The theorem places no upper bound on extension complexity. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

namespace Criteria
variable {n h s k r : ℕ} (b : Criteria n h s k r) [NeZero k]

include b

lemma small_tolerance (hr : 0 < r) : b.τ < 1 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn : (1:ℝ) ≤ n := by exact_mod_cast b.size
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  by_contra! ht
  have hh : (1:ℝ)*(4*1*1*1) ≤ (r:ℝ)*(4*n*k*b.τ) := by gcongr
  linarith [b.error]

lemma moments_large (hr : 0 < r) : 2*k < b.q := by
  have hτ := b.small_tolerance hr
  by_contra! hq
  have h2 := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    (show 2*b.q ≤ 4*k by omega)
  rw [pow_mul] at h2
  norm_num at h2
  have hh : (1:ℝ) ≤ 2^(4*k)*(1/4)^b.q := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr h2
  linarith [b.numbers.cutoff]

lemma repairs_large (hr : 0 < r) : 2*k < b.K := by
  have hh := b.support.lower
  have hs := b.support.layer
  have hg := b.support.gp
  have hg' : b.γ ≤ b.ν := by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    have hc : (1:ℝ)*1*b.γ ≤ (r:ℝ)*h*b.γ := by gcongr
    simpa using hc.trans b.support.fixed.le
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) b.s_small 2
  have hρ : b.ρ ≤ (2:ℝ)^(2*k) := by
    rw [mul_comm 2 k,pow_mul]
    exact (b.risk_hi hr).trans he
  have ht : (1/2:ℝ)^b.K ≤ b.ν * 2^(2*k) := by
    have hc : (1/2:ℝ)^b.K ≤ (n+1:ℝ)*(1/2)^b.K :=
      le_mul_of_one_le_left (by positivity) (by simp)
    refine (hc.trans b.support.tail).trans ?_
    exact (div_le_self (mul_nonneg hg.le b.support.rp.le) (by norm_num)).trans
      (mul_le_mul hg' hρ b.support.rp.le (hg.le.trans hg'))
  by_contra! hk
  have hb : (1:ℝ) ≤ (2:ℝ)^(2*k)*(1/2)^b.K := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hk)
  have ht' := hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_left_comm _ b.ν,← pow_add,show 2*k+2*k = 4*k by omega,mul_comm] at ht'
  linarith [b.small,b.small_tolerance hr]

omit [NeZero k] in
lemma load_necessary : (b.η * b.δ) ≤ 1/1024 := by
  linarith [b.load,padFee_nn (4*k-3) s]

omit [NeZero k] in
lemma count_necessary :
    10^35 * (k:ℝ)^2 * (b.q:ℝ)^2 ≤ b.K * b.η * (s:ℝ)^2 := by
  have hq := b.numbers.qp
  have hs := b.support.layer
  have hb : 10^33*(k:ℝ)^2 ≤ LinearLayer.budget k := by
    unfold LinearLayer.budget price fine BranchingLists.rate
    norm_num
    nlinarith [sq_nonneg (k:ℝ)]
  have hh : cost (LinearLayer.budget k) (base b.q) s 2 2 ≤ b.K*b.η :=
    le_trans (le_add_of_nonneg_right (cost_nn (highPrice_nn _ _) _ _)) b.numbers.both
  have hcost : 10^33*(k:ℝ)^2 * (2/(s*base b.q))^2 ≤ b.K * b.η := by
    rw [cost,Nat.cast_ofNat] at hh
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans hh
  rw [scalar_eq] at hcost
  field_simp at hcost
  linarith [show (0:ℝ) ≤ (k:ℝ)^2 * (b.q:ℝ)^2 by positivity]

lemma branch_cap (hr : 0 < r) : 10^38 * (r:ℝ) * (k:ℝ)^5 < (s:ℝ)^3 := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hq : 2*(k:ℝ) ≤ b.q := by exact_mod_cast (b.moments_large hr).le
  have hK : 2*(k:ℝ) ≤ b.K := by exact_mod_cast (b.repairs_large hr).le
  have hp : (0:ℝ) < b.K := by linarith
  have he : ((h-2*s:ℕ):ℝ) ≤ s := by
    have := b.support.upper
    exact_mod_cast (show h-2*s ≤ s by omega)
  have hh := b.support.budget.trans (mul_le_mul_of_nonneg_right he b.support.positive.le)
  have ht := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ b.η*(s:ℝ)^2 from mul_nonneg b.numbers.ep (sq_nonneg _))
  have hu := mul_le_mul_of_nonneg_right b.load_necessary
    (show (0:ℝ) ≤ (s:ℝ)^3 by positivity)
  have hc : 10^35 * (k:ℝ)^2 * (2*(k:ℝ))^2 ≤ b.K*b.η*(s:ℝ)^2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2)
      (by positivity)) b.count_necessary
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ (r:ℝ)*(2*b.K) by positivity)
  have hlow := mul_le_mul_of_nonneg_right hK (show 0 ≤ (r:ℝ)*(k:ℝ)^4 by positivity)
  linarith [show 0 < (r:ℝ)*(k:ℝ)^5 by positivity]

theorem ceiling : 10^43 * (r:ℝ) * log (2*s:ℝ)^5 < (s:ℝ)^3 := by
  have hs : (1:ℝ) ≤ s := by exact_mod_cast b.support.layer
  have hl := log_nonneg (show (1:ℝ) ≤ 2*s by linarith)
  by_cases hr : r = 0
  · rw [hr,Nat.cast_zero,mul_zero,zero_mul]
    exact pow_pos (by linarith) 3
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) b.branch.le 5) (Nat.cast_nonneg (α := ℝ) r)
  linarith [b.branch_cap (Nat.pos_of_ne_zero hr),
    show (0:ℝ) ≤ (r:ℝ)*log (2*s:ℝ)^5 by positivity]

end Criteria
end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
