module

public import Lemmata.TspBounds.Common.Shuffle
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lemmata.TspBounds

/-! Independent finite products and a weighted transfer estimate on
an open chain. No independence of the two ends of a transition is used. -/
noncomputable section
namespace TspCount
open Finset
open scoped BigOperators

lemma mean_prod {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (f : I → J → ℝ) :
    (𝔼 x : I → J, ∏ i, f i (x i)) = ∏ i, 𝔼 j, f i j := by
  simp only [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum f,
    prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

lemma mean_pair {I J : Type} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [univ_product_univ] using expect_product univ univ f

lemma uncons {I : Type} [Fintype I] {l : ℕ} (f : (Fin (l+1) → I) → ℝ) :
    (∑ x, f x) = ∑ a : I, ∑ y : Fin l → I, f (Fin.cons (α := fun _ => I) a y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l+1) => I)) f,Fintype.sum_prod_type]
  rfl

variable {I : Type} [Fintype I] {M : I → I → ℝ} {a : I → ℝ} {B C : ℝ}

def seqWeight {l : ℕ} (M : I → I → ℝ) (x : Fin (l+1) → I) :=
  ∏ i : Fin l, M (x i.castSucc) (x i.succ)

def fixed {l : ℕ} (M : I → I → ℝ) (i : I) (y : Fin l → I) :=
  seqWeight M (Fin.cons (α := fun _ => I) i y)

omit [Fintype I] in
lemma fixed_step {l : ℕ} (i j : I) (y : Fin l → I) :
    fixed M i (Fin.cons (α := fun _ => I) j y) = M i j * fixed M j y := by
  let z : Fin (l+1) → I := Fin.cons (α := fun _ => I) j y
  change fixed M i z = _
  rw [fixed,seqWeight,Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,← Fin.succ_castSucc]
  rfl

theorem chain_start (hn : ∀ i j, 0 ≤ M i j) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ i, 1 ≤ B*a i) (h : ∀ i, (∑ j, M i j * a j) ≤ C*a i) (l : ℕ) (i : I) :
    (∑ y : Fin l → I, fixed M i y) ≤ B*C^l*a i := by
  induction l generalizing i with
  | zero => simpa [fixed,seqWeight] using hb i
  | succ l ih =>
    rw [uncons]
    calc
      _ = ∑ j, M i j * ∑ y : Fin l → I, fixed M j y := by
        simp only [fixed_step,mul_sum]
      _ ≤ ∑ j, M i j * (B*C^l*a j) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hn _ _)
      _ = B*C^l * ∑ j, M i j * a j := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ B*C^l * (C*a i) := mul_le_mul_of_nonneg_left (h i) (by positivity)
      _ = _ := by ring

theorem chain (hn : ∀ i j, 0 ≤ M i j) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ i, 1 ≤ B*a i) (h : ∀ i, (∑ j, M i j * a j) ≤ C*a i) (l : ℕ) :
    (∑ x : Fin (l+1) → I, seqWeight M x) ≤ B*C^l * ∑ i, a i := by
  rw [uncons,mul_sum]
  exact sum_le_sum fun i _ => chain_start hn hB hC hb h l i

end TspCount
