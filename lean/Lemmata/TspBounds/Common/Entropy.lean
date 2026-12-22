module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lemmata.TspBounds

/-! Any prescribed exponential budget accommodates a sufficiently
sparse family of mark sets. This only uses a product expansion. -/
noncomputable section
namespace TspCount
open Finset Real

theorem sparse_count {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ K : ℕ, k ≤ K ∧ ∀ (I : Type) [Fintype I] (F : Finset (Finset I)),
      (∀ S ∈ F, (K:ℝ)*S.card ≤ 2*Fintype.card I) →
      (F.card : ℝ) ≤ exp (2*ε*Fintype.card I) := by
  let q := ε⁻¹
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨l,hl⟩ := exists_nat_gt (2*q/ε)
  let K := max k l
  have hk : 2*q ≤ K*ε := (div_le_iff₀ hε).mp
    (hl.le.trans (by exact_mod_cast le_max_right k l))
  have hs : exp (-q) ≤ ε := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) hε]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp q)
  refine ⟨K,le_max_left _ _,?_⟩
  intro I _ F hF
  let m := (Fintype.card I:ℝ)
  let x := exp (-q)
  have he (S) (hS : S ∈ F) : exp (-(ε*m)) ≤ ∏ _i ∈ S, x := by
    rw [prod_const,← exp_nat_mul]
    apply exp_le_exp.mpr
    dsimp only [m]
    linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) S.card),
      mul_le_mul_of_nonneg_left (hF S hS) hε.le]
  have h₁ : 1 + x ≤ exp ε := by unfold x; linarith [add_one_le_exp ε]
  have t : (F.card : ℝ) * exp (-(ε*m)) ≤ exp (ε*m) := calc
    _ = ∑ _S ∈ F, exp (-(ε*m)) := by simp
    _ ≤ ∑ S ∈ F, ∏ _i ∈ S, x := sum_le_sum he
    _ ≤ ∑ S ∈ (univ : Finset I).powerset, ∏ _i ∈ S, x := by
      exact sum_le_sum_of_subset_of_nonneg (fun S _ => mem_powerset.mpr (subset_univ S))
        (fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le)
    _ = (1 + x)^Fintype.card I := by rw [← prod_one_add,prod_const,card_univ]
    _ ≤ (exp ε)^Fintype.card I := pow_le_pow_left₀ (by unfold x; positivity) h₁ _
    _ = _ := by rw [← exp_nat_mul,mul_comm]
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add] at t
  exact t.trans_eq (congrArg exp (by unfold m; ring))

end TspCount
