module

public import Lemmata.TspBounds.Common.Types

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Uniform shuffles on a binary alphabet. The output of a shuffle
is controlled by a single test vector determined by the input weight. -/

noncomputable section
namespace TspCount
open Finset FixedHost.Rank
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

def move (σ : Equiv.Perm I) : Equiv.Perm (Cube I) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

lemma same_orbit (f : Cube I → ℝ) (x y : Cube I) (h : ones x = ones y) :
    (𝔼 σ : Equiv.Perm I, f (x ∘ σ)) = 𝔼 σ : Equiv.Perm I, f (y ∘ σ) := by
  obtain ⟨τ,rfl⟩ := transitive x y h
  exact Fintype.expect_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

theorem shuffle_eq (f : Cube I → ℝ) (x : Cube I) :
    mult x * (𝔼 σ : Equiv.Perm I, f (x ∘ σ)) =
      ∑ y with ones y = ones x, f y := by
  let S := univ.filter fun y : Cube I => ones y = ones x
  have he (σ : Equiv.Perm I) : (∑ y ∈ S, f (y ∘ σ)) = ∑ y ∈ S, f y := by
    refine sum_equiv (move σ) ?_ (fun _ _ => rfl)
    simp [S,move,amp_invariant]
  calc
    _ = ∑ y ∈ S, 𝔼 σ : Equiv.Perm I, f (y ∘ σ) := by
      rw [show mult x = (S.card:ℝ) by simp [S,choose_count,mult], ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun y hy => same_orbit _ _ _ (mem_filter.mp hy).2.symm
    _ = _ := by
      rw [← expect_sum_comm]
      simp_rw [he]
      simp [S]

omit [DecidableEq I] in
lemma amp_same (x y : Cube I) (h : ones y = ones x) : amp y = amp x := by
  simp [amp,mult,h]

omit [DecidableEq I] in
lemma coeff_same (f : Bool → ℝ) (x y : Cube I) (h : ones y = ones x) :
    coeff f y = coeff f x := by rw [coeff_eq,coeff_eq,h]

theorem shuffle (f : Cube I → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Cube I) :
    (𝔼 σ : Equiv.Perm I, f (x ∘ σ)) ≤
      amp x * ((Fintype.card I+1:ℝ) * ∑ y, f y * coeff (vec (Fintype.card I) (ones x)) y) := by
  let v := vec (Fintype.card I) (ones x)
  let c := (Fintype.card I+1:ℝ)
  let S := univ.filter fun y : Cube I => ones y = ones x
  have hp (y : Cube I) := (coeff_pos (unit (ones_le x)) y).le
  calc
    _ = amp x * ∑ y ∈ S, f y * amp x := by
      rw [← sum_mul,show (∑ y ∈ S, f y) = _ from (shuffle_eq f x).symm]
      linear_combination -(𝔼 σ : Equiv.Perm I, f (x ∘ σ)) * amp_sq x
    _ ≤ amp x * ∑ y ∈ S, f y * (c * coeff v y) := by
      apply mul_le_mul_of_nonneg_left _ (amp_pos x).le
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hf y)
      rw [coeff_same v x y (mem_filter.mp hy).2]
      exact amp_coeff x
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (amp_pos x).le
      rw [mul_sum]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun y => ones y = ones x) univ)
        (fun y _ _ => mul_nonneg (by positivity) (mul_nonneg (hf y) (hp y))))
      exact sum_le_sum fun y _ => le_of_eq (mul_left_comm _ _ _)

lemma amp_by_sum (f : Cube I → ℝ) (hf : ∀ x, 0 ≤ f x) (b : ℝ)
    (h : ∀ v, UnitPair v → (∑ y, f y * coeff v y) ≤ b) :
    (∑ y, f y * amp y) ≤ (Fintype.card I+1:ℝ)^2 * b := by
  let c := (Fintype.card I+1:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  rw [by_weight]
  calc
    _ ≤ ∑ _k ∈ range (Fintype.card I + 1), c*b := by
      refine sum_le_sum fun k hk => ?_
      have hu := unit (Nat.le_of_lt_succ (mem_range.mp hk))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h _ hu) hc)
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun y => ones y = k) univ)
        fun y _ _ => mul_nonneg hc (mul_nonneg (hf y) (coeff_pos hu y).le))
      refine sum_le_sum fun y hy => ?_
      rw [mul_left_comm,← (mem_filter.mp hy).2]
      exact mul_le_mul_of_nonneg_left (amp_coeff y) (hf y)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,c]; ring

end TspCount
