module

public import Lemmata.TspBounds.Common.Chain

@[expose] public section

namespace Lemmata.TspBounds

noncomputable section
namespace TspCount
open Finset Filter
open scoped BigOperators

lemma absorb_poly (a : ℝ) (ha : 0 ≤ a) (k : ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, (a*n+1)^k ≤ b^n := by
  have hp := tendsto_pow_const_div_const_pow_of_one_lt k hb
  have ht := hp.eventually (gt_mem_nhds (by positivity : 0 < ((a+1)^k)⁻¹))
  filter_upwards [ht,eventually_ge_atTop (1:ℕ)] with n hn hn'
  change (n:ℝ)^k / b^n < ((a+1)^k)⁻¹ at hn
  have hb' : 0 < b := by linarith
  rw [← one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hn
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (show a*n+1 ≤ (a+1)*n by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn']) k) ?_
  rw [mul_pow]
  exact hn.le

lemma have_small {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {a : ℝ}
    (h : (𝔼 i, f i) < a) : ∃ i, f i < a := by
  by_contra! h'
  exact h.not_ge ((Fintype.expect_const a).symm.trans_le (expect_le_expect fun i _ => h' i))

lemma have_le {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) : ∃ i, f i ≤ 𝔼 j, f j := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  exact ⟨i,(Fintype.expect_const (f i)).symm.trans_le (expect_le_expect hi)⟩

end TspCount
