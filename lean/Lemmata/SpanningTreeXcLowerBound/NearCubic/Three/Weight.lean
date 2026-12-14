module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Gap

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! We pair each change in singleton weight with the same change
on its upward edge. Only the zeroed tips contribute a loss. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} [NeZero k] {p q : Pos k t} {J : Finset (Pos k t)}
variable {R : ℝ}

def arity (k t : ℕ) := (t+3)*k
lemma arity_pos (k t : ℕ) [NeZero k] : 0 < arity k t :=
  Nat.mul_pos (by omega) (NeZero.pos _)

def wt (R : ℝ) : Pos k t → ℝ
  | .inl _ => 1
  | .inr (_,j) => 1 / R^(t-1-j.val)

def tipWt (t : ℕ) (R : ℝ) := 1 / R^(t-1)

def alpha (R : ℝ) (p : Pos k t) := if Tip p then 0 else wt R p*coeff p
def priceSum (k t : ℕ) [NeZero k] (R : ℝ) :=
  ∑ p ∈ edges k t, wt R p*pairValue p

omit [NeZero k] in
lemma wt_pos (hR : 1 ≤ R) (p : Pos k t) : 0 < wt R p := by
  have : 0 < R := zero_lt_one.trans_le hR
  rcases p with i | ⟨i,j⟩ <;> rw [wt] <;> positivity

omit [NeZero k] in
lemma wt_le (hR : 1 ≤ R) (p : Pos k t) : wt R p ≤ 1 := by
  rcases p with i | ⟨i,j⟩
  · exact le_rfl
  rw [wt]
  exact div_le_self zero_le_one (one_le_pow₀ hR)

omit [NeZero k] in
lemma wt_step (hR : 1 ≤ R) (i : Fin k) (j : Fin t) :
    wt R (x i j.succ) / R ≤ wt R (x i j.castSucc) := by
  have hn : 0 < R := zero_lt_one.trans_le hR
  simp only [wt,Fin.val_succ,Fin.val_castSucc,div_div]
  rw [← pow_succ]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hR (show t - 1 - j.val ≤ t - 1 - (j.val+1) + 1 by omega))

omit [NeZero k] in
@[simp] lemma wt_top (R : ℝ) (i : Fin k) (t : ℕ) : wt R (topX t i) = 1 := by
  simp [wt]

lemma alpha_nn (hR : 1 ≤ R) (p : Pos k t) : 0 ≤ alpha R p := by
  unfold alpha
  split
  · exact le_rfl
  · exact mul_nonneg (wt_pos hR _).le (coeff_nn _)

lemma alpha_le (hR : 1 ≤ R) (p : Pos k t) : alpha R p ≤ coeff p := by
  unfold alpha
  split
  · exact coeff_nn _
  · exact mul_le_of_le_one_left (coeff_nn _) (wt_le hR _)

lemma alpha_sum (hR : 1 ≤ R) (k t : ℕ) [NeZero k] :
    (∑ p : Pos k t, alpha R p) ≤ (arity k t:ℝ) := by
  refine (sum_le_sum (fun p _ => alpha_le hR p)).trans ?_
  rw [coeff_sum,arity,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith

lemma weight_identity (R : ℝ) (p : Pos k t) :
    alpha R p*coeff p + tipWt t R*test (Tip p) + pairValue p =
      coeff p ^ 2 + wt R p*pairValue p := by
  rcases p with i | ⟨i,j⟩
  · change alpha R (c t i)*coeff (c t i) + _ + _ = _
    rw [alpha,ite_eq_right (no_tip_c t i),no (no_tip_c t i),wt]
    ring
  · have he : wt R (x i j) * test (Tip (x i j)) = tipWt t R * test (Tip (x i j)) := by
      by_cases h : j = 0
      · subst j
        simp [wt,tipWt]
      · simp [h,test]
    change alpha R (x i j)*coeff (x i j) + tipWt t R*test (Tip (x i j)) + _ = _
    rw [← he,alpha]
    have hs : ((if Tip (x i j) then 0 else wt R (x i j)*coeff (x i j)) * coeff (x i j) +
        wt R (x i j)*test (Tip (x i j))) = wt R (x i j) := by
      by_cases h : Tip (x i j) <;> simp only [h,coeff_x,test,ite_true,ite_false] <;> ring
    rw [hs,coeff_x]
    change wt R (x i j) + pairValue (x i j) = 1^2 + wt R (x i j)*pairValue (x i j)
    cases j using Fin.lastCases with
    | last => rw [wt_top]; ring
    | cast j => rw [pairValue,parent_x,coeff_x,coeff_x]; ring

theorem weighted_gap (k t : ℕ) [NeZero k] (R : ℝ) :
    (∑ p : Pos k t, alpha R p*coeff p) + k*tipWt t R = priceSum k t R + 1 := by
  have h := sum_congr (s₁ := (univ : Finset (Pos k t))) rfl (fun p _ => weight_identity R p)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_tip,sum_add_distrib,coeff_gap] at h
  have hu : (∑ p : Pos k t, pairValue p) = pairValue (center k t) + pairSum k t :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have hv : (∑ p : Pos k t, wt R p * pairValue p) =
      pairValue (center k t) + priceSum k t R := by
    rw [← add_sum_erase _ _ (mem_univ (center k t)),wt,one_mul]
    rfl
  rw [hu,hv] at h
  linarith

lemma priceSum_le (k t : ℕ) [NeZero k] (hR : 1 ≤ R) :
    priceSum k t R ≤ 5*arity k t := by
  have hv (q : Pos k t) (_ : q ∈ edges k t) : wt R q*pairValue q ≤ 5 := by
    have h : pairValue q ≤ 5 := by
      unfold pairValue
      linarith [coeff_le q,coeff_le (parent q)]
    exact (mul_le_mul_of_nonneg_left h (wt_pos hR _).le).trans
      (mul_le_of_le_one_left (by norm_num) (wt_le hR _))
  have hh := sum_le_sum hv
  rw [sum_const,nsmul_eq_mul,card_edges_real] at hh
  rw [priceSum,arity,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
