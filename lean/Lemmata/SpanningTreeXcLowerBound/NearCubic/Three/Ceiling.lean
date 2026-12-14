module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Necessary

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Sharp exponent for these explicit sufficient conditions. The
ordinary comparison forces both its moment order and its repair
budget to grow logarithmically. No upper bound on nonnegative rank
is asserted. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

namespace Criteria
variable {n h s k t r : ℕ} (b : Criteria n h s k t r) [NeZero k]
include b

lemma tolerance_small (hr : 0 < r) : (n:ℝ)*b.τ < 1 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm : (1:ℝ) ≤ arity k t := by exact_mod_cast arity_pos _ _
  have ht := b.numbers.mp.trans_le b.numbers.mt
  have h : (1:ℝ)*(80*n*1*b.τ) ≤ (r:ℝ)*(80*n*arity k t*b.τ) := by gcongr
  linarith [b.error,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht.le]

lemma q_required (hr : 0 < r) : log n ≤ 3*(b.q:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast b.size
  have h := mul_le_mul_of_nonneg_left (b.numbers.cutoff.trans b.numbers.mt) hn.le
  have hq := h.trans_lt (b.tolerance_small hr)
  rw [div_pow,one_pow,mul_one_div,div_lt_one (by positivity)] at hq
  have hh := log_le_log hn hq.le
  rw [log_pow] at hh
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) (Nat.cast_nonneg (α := ℝ) b.q)])

lemma signal_lo (hr : 0 < r) : (r:ℝ)*b.γ false ≤ b.σ := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast b.size
  have ht := b.numbers.mp.trans_le b.numbers.mt
  have hh : b.τ < 1 := lt_of_le_of_lt (le_mul_of_one_le_left ht.le hn) (b.tolerance_small hr)
  have hν : b.ν false < 1 := by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h := le_mul_of_one_le_left (b.support.signal false).le hr'
    linarith [b.support.ordinary,b.support.signal false]
  have hhit := b.support.hit false
  have hb : (1:ℝ) ≤ b.b false := by
    have hx : 0 < b.b false := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hhit
      norm_num at hhit
      linarith
    exact_mod_cast hx
  have hγ : b.γ false ≤ 2*b.ν false := by
    linarith [le_mul_of_one_le_left (b.support.gp false).le hb,
      show 0 ≤ (1/2:ℝ)^(b.b false) by positivity, b.support.signal false]
  exact (mul_le_mul_of_nonneg_left hγ (by positivity : 0 ≤ (r:ℝ))).trans
    (b.support.ordinary.trans b.numbers.ts)

lemma K_required (hr : s ≤ r) : log n ≤ (b.K:ℝ) := by
  have hr' := b.support.sp.trans_le hr
  have hrp : (0:ℝ) < r := by exact_mod_cast hr'
  have hsp : (0:ℝ) < s := by exact_mod_cast b.support.sp
  have hn : (0:ℝ) < n := by exact_mod_cast b.size
  have hρ := b.risk_required
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_one (by positivity)] at hρ
  have hg := b.support.gp false
  have hp := b.support.rp false
  have hh : b.γ false * b.ρ false ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hrp)
    have hsq := pow_le_pow_left₀ hsp.le (Nat.cast_le.mpr hr : (s:ℝ) ≤ r) 2
    linarith [mul_le_mul_of_nonneg_right (b.signal_lo hr') (by positivity :
      0 ≤ (r:ℝ)*b.ρ false)]
  have hb : (n:ℝ)*(1/2)^b.K ≤ 1 := by
    linarith [b.support.tail false,show 0 ≤ (1/2:ℝ)^b.K by positivity]
  rw [div_pow,one_pow,mul_one_div,div_le_one (by positivity)] at hb
  have hl := log_le_log hn hb
  rw [log_pow] at hl
  exact hl.trans (by linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) (Nat.cast_nonneg (α := ℝ) b.K)])

omit [NeZero k] in
lemma load_necessary : b.η*b.δ ≤ 1/1000000 := by
  linarith [b.load,padFee_nn (arity k t) s]

omit [NeZero k] in
lemma count_necessary : 256 * (b.q:ℝ)^2 ≤ b.K*b.η*(s:ℝ)^2 := by
  have hq := b.numbers.qp
  have hs := b.support.sp
  have hh : cost (price b.R) (base b.q) s 2 2 ≤ b.K*b.η :=
    le_trans (le_add_of_nonneg_right
      (cost_nn (highPrice_nn _ _) (base_pos b.numbers.high.order).le _ _ _)) b.numbers.both
  have hcost : (2/(s*base b.q))^2 ≤ b.K*b.η := by
    rw [cost,Nat.cast_ofNat] at hh
    exact (le_mul_of_one_le_left (sq_nonneg _) b.price_one).trans hh
  rw [scalar_eq] at hcost
  field_simp at hcost
  linarith

omit [NeZero k] in
lemma resource_limit : 10^9 * (r:ℝ)*b.K*(b.q:ℝ)^2 ≤ (s:ℝ)^3 := by
  have he : ((h-2*s:ℕ):ℝ) ≤ s := by
    have := b.support.up
    exact_mod_cast (show h-2*s ≤ s by omega)
  have hh := b.support.budget.trans (mul_le_mul_of_nonneg_right he b.support.pos.le)
  have ht := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ b.η*(s:ℝ)^2 from mul_nonneg b.numbers.ep (sq_nonneg _))
  have hu := mul_le_mul_of_nonneg_right b.load_necessary
    (show (0:ℝ) ≤ (s:ℝ)^3 by positivity)
  have hm := mul_le_mul_of_nonneg_left b.count_necessary
    (show 0 ≤ (r:ℝ)*(4*b.K) by positivity)
  linarith [show 0 ≤ (r:ℝ)*b.K*(b.q:ℝ)^2 by positivity]

theorem ceiling (hs : s ≤ n) : (r:ℝ)*log n ^ 3 < (n:ℝ)^3 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast b.size
  have hn' : (0:ℝ) < n := by linarith
  have hl := log_nonneg hn
  rcases le_or_gt s r with hr|hr
  · have hh := mul_le_mul (b.K_required hr)
      (pow_le_pow_left₀ hl (b.q_required (b.support.sp.trans_le hr)) 2) (sq_nonneg _)
      (Nat.cast_nonneg _)
    have hs' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_le.mpr hs) 3
    linarith [b.resource_limit,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) r),
      pow_pos hn' 3]
  · have hm := arity_pos k t
    have h7 : (6:ℝ) < n := by
      have := b.support.room
      exact_mod_cast (show 6 < n by omega)
    have hh := pow_div_factorial_le_exp (log n) hl 3
    rw [exp_log hn'] at hh
    norm_num [Nat.factorial] at hh
    have hr' : (r:ℝ) ≤ n := by exact_mod_cast hr.le.trans hs
    linarith [mul_le_mul hr' (show log n ^ 3 ≤ 6*(n:ℝ) by linarith)
      (pow_nonneg hl 3) hn'.le,mul_lt_mul_of_pos_right h7 (sq_pos_of_pos hn')]

end Criteria
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
