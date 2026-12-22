module

public import Lemmata.TspBounds.Weighted.Connectivity

@[expose] public section

namespace Lemmata.TspBounds

/-! The expected cost of excluding disconnected boards is at most 1/n. -/
noncomputable section
namespace TspWeighted
open Finset TspCount Filter
open scoped BigOperators
variable {l n k : ℕ}

lemma choose_lower (h : k ∈ goodWeights n) : n ≤ n.choose k := by
  obtain ⟨hl,hr⟩ := mem_filter.mp h
  have hk := mem_range.mp hl
  have step (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ n/2) : n ≤ n.choose i := by
    induction hi with
    | refl => simp
    | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hh : k ≤ n/2
  · exact step k hr hh
  rw [← Nat.choose_symm hk.le]
  exact step _ (by omega) (by omega)

lemma match_mean (σ : Equiv.Perm (Fin n)) (p q : Pattern n) (hp : ones p = k)
    (hq : ones q = k) :
    (𝔼 τ, matchLayer p q σ τ) = ((n.choose k:ℝ))⁻¹ := by
  have he := shuffle_eq (fun x => if x = q then (1:ℝ) else 0) (p ∘ σ.symm)
  simp only [mult,Fintype.card_fin,amp_invariant,hp] at he
  have hn : 0 < (n.choose k:ℝ) := by
    simpa [mult,hp] using mult_pos p
  apply mul_left_cancel₀ hn.ne'
  rw [mul_inv_cancel₀ hn.ne']
  exact he.trans (by simp [hq])

def three (A : Type) : A × A × A ≃ (Color → A) where
  toFun p i := match i.val with | 0 => p.1 | 1 => p.2.1 | _ => p.2.2
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

lemma average_two {A : Type} [Fintype A] [Nonempty A] (f : A → A → ℝ) :
    (𝔼 w : Color → A, f (w 0) (w 1)) = 𝔼 a, 𝔼 b, f a b := by
  refine Eq.trans (Fintype.expect_equiv (three A).symm _ (fun x => f x.1 x.2.1)
    (fun _ => rfl)) ?_
  rw [mean_pair]
  simp only [mean_pair,Fintype.expect_const]

lemma all_mean (l : ℕ) (p q : Pattern n) (hp : ones p = k) (hq : ones q = k) :
    (𝔼 w : Wiring l n, matchesAll p q w) = (n.choose k:ℝ)⁻¹ ^ (6*l) := by
  let f (a b : Shuffles l n) := ∏ j, matchLayer p q (a j) (b j)
  have he (a : Shuffles l n) : (𝔼 b, f a b) = (n.choose k:ℝ)⁻¹ ^ (6*l) := by
    rw [show (𝔼 b, f a b) = ∏ j, 𝔼 τ, matchLayer p q (a j) τ from
      mean_prod (fun j => matchLayer p q (a j))]
    simp only [match_mean _ p q hp hq,prod_const,card_univ,level_card]
  exact (average_two f).trans (by simp only [he,Fintype.expect_const])

lemma weight_mean (hl : 0 < l) (hk : k ∈ goodWeights n) :
    (𝔼 w : Wiring l n, ∑ p ∈ patterns n k, ∑ q ∈ patterns n k, matchesAll p q w) ≤
      ((n:ℝ)^2)⁻¹ := by
  have hh : (n:ℝ) ≤ n.choose k := by exact_mod_cast choose_lower hk
  have hn : 1 ≤ (n:ℝ) := by
    have := mem_range.mp (mem_filter.mp hk).1
    exact_mod_cast (show 1 ≤ n by omega)
  let a := (n.choose k:ℝ)
  have ha : 1 ≤ a := hn.trans hh
  have hc : #(patterns n k) = n.choose k := by simp [patterns,choose_count]
  rw [expect_sum_comm]
  calc
    _ = ∑ _p ∈ patterns n k, ∑ _q ∈ patterns n k, a⁻¹ ^ (6*l) := by
      refine sum_congr rfl fun p hp => ?_
      rw [expect_sum_comm]
      exact sum_congr rfl fun q hq =>
        all_mean l p q (mem_filter.mp hp).2 (mem_filter.mp hq).2
    _ = a^2 / a^(6*l) := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc,inv_pow,div_eq_mul_inv]
      unfold a; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
        (sq_nonneg a)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ ha (by omega))

theorem penalty_bound (hl : 0 < l) (hn : 8 < n) :
    (𝔼 w : Wiring l n, penalty w) < 1/8 := by
  have hh : 8 < (n:ℝ) := by exact_mod_cast hn
  have hc : #(goodWeights n) ≤ n := (card_filter_le _ _).trans (card_range _).le
  unfold penalty
  rw [expect_sum_comm]
  refine lt_of_le_of_lt (sum_le_sum fun k hk => weight_mean hl hk) ?_
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [show (#(goodWeights n):ℝ) ≤ n by exact_mod_cast hc]

end TspWeighted
