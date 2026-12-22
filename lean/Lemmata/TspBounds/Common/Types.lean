module

public import Lemmata.TspBounds.Common.Mode
public import Lemmata.BoundedIndependence.FixedHost.Rank.Permutation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

noncomputable section
namespace TspCount
open Finset FixedHost.Rank

variable {I : Type} [Fintype I]

def ones (x : Cube I) : ℕ := (univ.filter fun i => x i).card
lemma ones_le (x : Cube I) : ones x ≤ Fintype.card I := card_le_univ _

def mult (x : Cube I) : ℝ := (Fintype.card I).choose (ones x)
lemma mult_pos (x : Cube I) : 0 < mult x := by
  unfold mult
  exact_mod_cast Nat.choose_pos (ones_le x)

def amp (x : Cube I) : ℝ := (Real.sqrt (mult x))⁻¹
lemma amp_pos (x : Cube I) : 0 < amp x := inv_pos.mpr (Real.sqrt_pos.mpr (mult_pos x))

def coeff (f : Bool → ℝ) (x : Cube I) := ∏ i, f (x i)

lemma coeff_pos {f : Bool → ℝ} (hf : UnitPair f) (x : Cube I) :
    0 < coeff f x := prod_pos fun _ _ => hf.pos _

lemma coeff_eq (f : Bool → ℝ) (x : Cube I) :
    coeff f x = f true ^ ones x * f false ^ (Fintype.card I - ones x) := by
  have he (i) : f (x i) = if x i then f true else f false := by cases x i <;> rfl
  have ht := card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
  rw [card_univ] at ht
  simp only [coeff,he,prod_ite,prod_const,ones]
  rw [show (univ.filter fun i => ¬ x i = true).card =
      Fintype.card I - (univ.filter fun i => x i).card by omega]

lemma amp_sq (x : Cube I) : amp x ^ 2 * mult x = 1 := by
  rw [amp,inv_pow,Real.sq_sqrt (mult_pos x).le,inv_mul_cancel₀ (mult_pos x).ne']

lemma amp_coeff (x : Cube I) :
    amp x ≤ (Fintype.card I+1:ℝ) * coeff (vec (Fintype.card I) (ones x)) x := by
  let n := Fintype.card I
  let k := ones x
  have hk : k ≤ n := ones_le x
  have hx : 0 < prob n k := by unfold prob; positivity
  have hy : 0 < 1-prob n k := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr
    linarith [show (k:ℝ) ≤ n by exact_mod_cast hk]
  have hu : coeff (vec n k) x ^2 * mult x = bin n (prob n k) (1-prob n k) k := by
    rw [coeff_eq,mul_pow,← pow_mul,← pow_mul,mul_comm (ones x) 2,
      mul_comm (Fintype.card I - ones x) 2,pow_mul,pow_mul]
    simp only [vec,ite_true,Bool.false_eq_true,ite_false,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
    rfl
  have h : amp x ^ 2 ≤ (((n:ℝ)+1) * coeff (vec n k) x)^2 := by
    apply le_of_mul_le_mul_right _ (mult_pos x)
    rw [amp_sq,mul_pow,mul_assoc,hu]
    refine (mode hk).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · unfold bin; positivity
  have hp := coeff_pos (unit hk) x
  change _ ≤ ((n:ℝ)+1) * coeff (vec n k) x
  exact le_of_sq_le_sq h (by positivity)

lemma amp_invariant [DecidableEq I] (x : Cube I) (σ : Equiv.Perm I) :
    ones (x ∘ σ) = ones x := by
  apply card_equiv σ
  simp

lemma choose_count [DecidableEq I] (k : ℕ) :
    (univ.filter fun x : Cube I => ones x = k).card = (Fintype.card I).choose k := by
  rw [← card_univ (α := I),← card_powersetCard]
  refine card_bij' (fun x _ => univ.filter fun i => x i)
    (fun s _ i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
  · intro s hs
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [ones] using (mem_powersetCard.mp hs).2
  · intro x _
    funext i; simp
  · intro s _
    ext i; simp

lemma by_weight [DecidableEq I] (f : Cube I → ℝ) :
    (∑ x, f x) = ∑ k ∈ range (Fintype.card I+1), ∑ x with ones x = k, f x := by
  exact (sum_fiberwise_of_maps_to (g := ones) (s := univ)
    (t := range (Fintype.card I+1)) (fun x _ => mem_range.mpr (Nat.lt_succ_iff.mpr (ones_le x))) f).symm

lemma energy [DecidableEq I] :
    (∑ x : Cube I, amp x ^ 2) = Fintype.card I + (1:ℝ) := by
  rw [by_weight]
  have h (k : ℕ) (hk : k ∈ range (Fintype.card I+1)) :
      (∑ x : Cube I with ones x = k, amp x ^ 2) = 1 := by
    have hc : 0 < ((Fintype.card I).choose k:ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
    calc
      _ = ∑ _x ∈ (univ.filter fun x : Cube I => ones x = k),
          ((Fintype.card I).choose k:ℝ)⁻¹ := by
        apply sum_congr rfl
        intro x hx
        rw [amp,inv_pow,Real.sq_sqrt (mult_pos x).le,mult,(mem_filter.mp hx).2]
      _ = 1 := by rw [sum_const,choose_count,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']
  rw [sum_congr rfl h]; simp

lemma transitive (x y : Cube I) (h : ones x = ones y) :
    ∃ σ : Equiv.Perm I, y ∘ σ = x := by
  have ht : Fintype.card {i // x i = true} = Fintype.card {i // y i = true} := by
    simpa [Fintype.card_subtype,ones] using h
  have hf : Fintype.card {i // ¬ x i = true} = Fintype.card {i // ¬ y i = true} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,ht]
  let e := Fintype.equivOfCardEq ht
  let f := Fintype.equivOfCardEq hf
  let σ := ((Equiv.sumCompl (fun i => x i = true)).symm.trans
    (Equiv.sumCongr e f)).trans (Equiv.sumCompl (fun i => y i = true))
  refine ⟨σ,?_⟩
  funext i
  by_cases hi : x i = true
  · simp only [Function.comp_apply,σ,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos (p := fun i => x i = true) hi,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl,hi]
    exact (e ⟨i,hi⟩).property
  · simp only [Function.comp_apply,σ,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg (p := fun i => x i = true) hi,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
    exact (Bool.eq_false_iff.mpr (f ⟨i,hi⟩).property).trans (Bool.eq_false_iff.mpr hi).symm

end TspCount
