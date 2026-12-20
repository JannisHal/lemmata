module

public import Lemmata.BatchedCrossProduct.Charts
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Lemmata.TensorRank

namespace Lemmata.BatchedCrossProduct

abbrev FlatIndex := Fin 3 × Fin 6

def J {K : Type*} [Ring K] (a : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j => ∑ k, eps i k j * a k

/-- Factors of the cross matrix in a two-row chart. -/
def leftChart {K : Type*} [Ring K] (p n : Fin 3 → K) : Matrix (Fin 3) (Fin 2) K :=
  fun i => ![n i, -p i]

def rightChart {K : Type*} (p n : Fin 3 → K) : Matrix (Fin 2) (Fin 3) K := ![p,n]

theorem chart_factor {K : Type*} [Field K] (p n : Fin 3 → K) :
    J (crossProduct p n) = leftChart p n * rightChart p n := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [J, eps, cross_apply, leftChart, rightChart, Fin.sum_univ_succ] <;> ring

theorem J_factor {K : Type*} [Field K] (a : Fin 3 → K) :
    ∃ P : Matrix (Fin 3) (Fin 2) K, ∃ Q : Matrix (Fin 2) (Fin 3) K,
      J a = P * Q := by
  obtain ⟨p, _, n, rfl, _⟩ := common_chart a a
  exact ⟨_, _, chart_factor p n⟩

/-- Koszul flattening with rows indexed by the exterior coordinate and the output entry. -/
def flatten {K : Type*} [Ring K] (T : CrossTensor K) : Matrix FlatIndex FlatIndex K :=
  fun x y => ∑ a, eps x.1 a y.1 * T (coord a y.2 x.2)

/-- Twice the inverse of the target Koszul matrix. No division in this definition. -/
def inverse2 (K : Type*) [Ring K] : Matrix FlatIndex FlatIndex K :=
  fun x y => if col x.2 = col y.2 then
    (if x.1 = row x.2 ∧ y.1 = row y.2 then 1 else 0) -
      (if x.1 = row y.2 ∧ row x.2 = y.1 then 2 else 0)
    else 0

def inverse (K : Type*) [Field K] : Matrix FlatIndex FlatIndex K :=
  fun x y => (2 : K)⁻¹ * inverse2 K x y

set_option maxHeartbeats 8000000 in
/-- The inverse identity is a finite integer matrix computation, valid in any ring. -/
theorem mul_inverse2 {K : Type*} [CommRing K] :
    flatten (tensor K) * inverse2 K =
      (fun x y => if x = y then (2 : K) else 0) := by
  ext x y
  obtain ⟨i, c⟩ := x
  obtain ⟨j, b⟩ := y
  fin_cases i <;> fin_cases c <;> fin_cases j <;> fin_cases b <;>
    norm_num [flatten, inverse2, Matrix.mul_apply, Fintype.sum_prod_type,
      tensor_coord, row, col, eps, Fin.sum_univ_succ]

theorem mul_inverse {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    flatten (tensor K) * inverse K = 1 := by
  ext x y
  calc
    (flatten (tensor K) * inverse K) x y =
        (2 : K)⁻¹ * (flatten (tensor K) * inverse2 K) x y := by
      simp only [Matrix.mul_apply, inverse, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = (1 : Matrix FlatIndex FlatIndex K) x y := by
      rw [mul_inverse2]
      by_cases h : x = y <;> simp [Matrix.one_apply, h, h2]

/-- Select the two internal columns of one summand. -/
def blockU {K : Type*} {r : ℕ} (U : Matrix FlatIndex (Fin r × Fin 2) K)
    (j : Fin r) : Matrix FlatIndex (Fin 2) K := fun x k => U x (j, k)

/-- Select the corresponding two internal rows. -/
def blockV {K : Type*} {r : ℕ} (V : Matrix (Fin r × Fin 2) FlatIndex K)
    (j : Fin r) : Matrix (Fin 2) FlatIndex K := fun k y => V (j, k) y

def termU {K : Type*} [Field K] {r : ℕ}
    (w : Fin r → K) (v : Fin r → (i : Fin 3) → Shape i → K)
    (P : Fin r → Matrix (Fin 3) (Fin 2) K) : Matrix FlatIndex (Fin r × Fin 2) K :=
  fun x z => (w z.1 * v z.1 2 x.2) * P z.1 x.1 z.2

def termV {K : Type*} [Field K] {r : ℕ} (v : Fin r → (i : Fin 3) → Shape i → K)
    (Q : Fin r → Matrix (Fin 2) (Fin 3) K) : Matrix (Fin r × Fin 2) FlatIndex K :=
  fun z y => Q z.1 z.2 y.1 * v z.1 1 y.2

theorem factor_terms_with {K : Type*} [Field K] {T : CrossTensor K} {r : ℕ}
    (w : Fin r → K) (v : Fin r → (i : Fin 3) → Shape i → K)
    (ht : T = fun x => ∑ j, w j * Tensor.pure (v j) x)
    (P : Fin r → Matrix (Fin 3) (Fin 2) K) (Q : Fin r → Matrix (Fin 2) (Fin 3) K)
    (hpq : ∀ j, J (v j 0) = P j * Q j) :
    flatten T = termU w v P * termV v Q ∧
      ∀ j, flatten (fun x => w j * Tensor.pure (v j) x) =
        blockU (termU w v P) j * blockV (termV v Q) j := by
  let U := termU w v P
  let V := termV v Q
  have hterm (j : Fin r) (x y : FlatIndex) :
      (∑ a, eps x.1 a y.1 * (w j * (v j 0 a * v j 1 y.2 * v j 2 x.2))) =
        ∑ k : Fin 2, U x (j,k) * V (j,k) y := by
    calc
      (∑ a, eps x.1 a y.1 * (w j * (v j 0 a * v j 1 y.2 * v j 2 x.2))) =
          (w j * v j 1 y.2 * v j 2 x.2) * J (v j 0) x.1 y.1 := by
        unfold J
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = ∑ k : Fin 2, U x (j,k) * V (j,k) y := by
        rw [hpq j, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        dsimp [U,V,termU,termV]
        ring
  constructor
  · ext x y
    have hc (a : Fin 3) : T (coord a y.2 x.2) =
        ∑ j, w j * (v j 0 a * v j 1 y.2 * v j 2 x.2) := by
      rw [ht]
      simp only [pure_coord_apply]
    simp only [flatten, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact hterm j x y
  · intro j
    ext x y
    simp only [flatten, Matrix.mul_apply, pure_coord_apply, blockU, blockV]
    exact hterm j x y

/-- Concatenate the rank-two factorizations of the individual summand flattenings.
    The second equality records the original terms, not merely their sum. -/
theorem factor_terms {K : Type*} [Field K] {T : CrossTensor K} {r : ℕ}
    (w : Fin r → K) (v : Fin r → (i : Fin 3) → Shape i → K)
    (ht : T = fun x => ∑ j, w j * Tensor.pure (v j) x) :
    ∃ U : Matrix FlatIndex (Fin r × Fin 2) K,
      ∃ V : Matrix (Fin r × Fin 2) FlatIndex K,
        flatten T = U * V ∧
        ∀ j, flatten (fun x => w j * Tensor.pure (v j) x) = blockU U j * blockV V j := by
  choose P Q hpq using fun j : Fin r => J_factor (v j 0)
  exact ⟨_, _, factor_terms_with w v ht P Q hpq⟩

theorem factor_of_rankLE {K : Type*} [Field K] {T : CrossTensor K} {r : ℕ}
    (h : T.RankLE r) :
    ∃ U : Matrix FlatIndex (Fin r × Fin 2) K,
      ∃ V : Matrix (Fin r × Fin 2) FlatIndex K, flatten T = U * V := by
  obtain ⟨w,v,ht⟩ := h
  obtain ⟨U,V,hUV,_⟩ := factor_terms w v ht
  exact ⟨U,V,hUV⟩

/-- The 18×18 invertible Koszul matrix forces at least nine pure terms. -/
theorem nine_le_of_rankLE {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {r : ℕ} (h : (tensor K).RankLE r) : 9 ≤ r := by
  obtain ⟨U, V, hUV⟩ := factor_of_rankLE h
  have hfull := Matrix.rank_mul_le_left (flatten (tensor K)) (inverse K)
  rw [mul_inverse h2, Matrix.rank_one] at hfull
  have hprod := Matrix.rank_mul_le_left U V
  rw [← hUV] at hprod
  have hw := Matrix.rank_le_card_width U
  have hsize : 18 ≤ r * 2 := by
    have h := hfull.trans (hprod.trans hw)
    simpa [FlatIndex, Fintype.card_prod] using h
  omega

theorem nine_le_rank {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    9 ≤ (tensor K).rank :=
  nine_le_of_rankLE h2 (Tensor.rankLE_rank _)

end Lemmata.BatchedCrossProduct
