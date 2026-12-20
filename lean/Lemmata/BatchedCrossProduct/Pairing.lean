module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Lemmata.BatchedCrossProduct

open Matrix

variable {K : Type*} [Field K]

def wedge (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

private def rot (x : Fin 2 → K) : Fin 2 → K := ![x 1, -x 0]

private theorem dot_rot (x y : Fin 2 → K) : x ⬝ᵥ rot y = wedge x y := by
  simp [dotProduct, rot, wedge, Fin.sum_univ_two, sub_eq_add_neg]

private theorem wedge_smul (x y : Fin 2 → K) (t : K) :
    wedge x (t • y) = t * wedge x y := by simp [wedge]; ring

private theorem parallel_of_wedge {x y : Fin 2 → K} (hy : y ≠ 0) (h : wedge x y = 0) :
    ∃ t : K, x = t • y := by
  unfold wedge at h
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun e => hy (by funext i; fin_cases i <;> assumption)
    refine ⟨x 1 / y 1, ?_⟩
    funext i
    simp [h0, h1] at h
    fin_cases i <;> simp [h0, h1, h]
  · refine ⟨x 0 / y 0, ?_⟩
    funext i
    fin_cases i <;> simp [h0]
    field_simp
    linear_combination -h

private theorem normal_of_orthogonal {u v : Fin 2 → K} (hu : u ≠ 0) (h : u ⬝ᵥ v = 0) :
    ∃ t : K, v = t • rot u := by
  apply parallel_of_wedge
  · intro e
    apply hu
    have h0 := congrFun e 0
    have h1 := congrFun e 1
    funext i
    fin_cases i
    · simpa [rot] using h1
    · simpa [rot] using h0
  · simp [dotProduct, Fin.sum_univ_two] at h
    simp [wedge, rot]
    linear_combination -h

theorem wedge_ne_of_self {A E u v : Fin 2 → K} (ha : A ⬝ᵥ v ≠ 0)
    (hs : E ⬝ᵥ u = -(A ⬝ᵥ v)) (h0 : u ⬝ᵥ v = 0) : wedge A u ≠ 0 := by
  have hu : u ≠ 0 := by rintro rfl; exact ha (by simpa only [dotProduct_zero, zero_eq_neg] using hs)
  obtain ⟨t, rfl⟩ := normal_of_orthogonal hu h0
  rw [dotProduct_smul, smul_eq_mul, dot_rot] at ha
  exact (mul_ne_zero_iff.mp ha).2

/-- In two annihilator charts with common second row, the self equations give
skew projected products. Two mixed entries of the cross equations then fix the
product of the mixed minors. The bottom rows of the B and C factors are u and v. -/
theorem pair_minors (A B C D E F u v u' v' : Fin 2 → K)
    (ha : A ⬝ᵥ v ≠ 0) (hd : D ⬝ᵥ v' ≠ 0)
    (hs : E ⬝ᵥ u = -(A ⬝ᵥ v)) (hs' : F ⬝ᵥ u' = -(D ⬝ᵥ v'))
    (h0 : u ⬝ᵥ v = 0) (h0' : u' ⬝ᵥ v' = 0) (hm : u' ⬝ᵥ v = 0)
    (hc : E ⬝ᵥ u' = 2 * (B ⬝ᵥ v)) (hc' : F ⬝ᵥ u = 2 * (C ⬝ᵥ v')) :
    4 * wedge B u' * wedge C u = wedge A u * wedge D u' := by
  have hu : u ≠ 0 := by rintro rfl; exact ha (by simpa only [dotProduct_zero, zero_eq_neg] using hs)
  have hu' : u' ≠ 0 := by rintro rfl; exact hd (by simpa only [dotProduct_zero, zero_eq_neg] using hs')
  obtain ⟨t, rfl⟩ := normal_of_orthogonal hu h0
  obtain ⟨s, rfl⟩ := normal_of_orthogonal hu' h0'
  simp only [dotProduct_smul, smul_eq_mul, dot_rot] at ha hd hm hs hs' hc hc'
  obtain ⟨t0, _⟩ := mul_ne_zero_iff.mp ha
  obtain ⟨s0, _⟩ := mul_ne_zero_iff.mp hd
  obtain ⟨r, rfl⟩ := parallel_of_wedge hu ((mul_eq_zero.mp hm).resolve_left t0)
  simp only [dotProduct_smul, smul_eq_mul, wedge_smul] at hs' hc hc' ⊢
  have hB : 2 * wedge B u = -r * wedge A u := by
    apply (mul_right_inj' t0).mp
    linear_combination -hc + r * hs
  have hC : 2 * r * wedge C u = -wedge D u := by
    have hr : r ≠ 0 := by rintro rfl; simp at hu'
    apply (mul_right_inj' (mul_ne_zero s0 hr)).mp
    linear_combination -r * hc' + hs'
  linear_combination 2*r*wedge C u*hB - r*wedge A u*hC

end Lemmata.BatchedCrossProduct
