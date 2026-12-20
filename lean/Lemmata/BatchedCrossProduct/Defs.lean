module

public import Lemmata.TensorRank.Def.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Lemmata.TensorRank

namespace Lemmata.BatchedCrossProduct

/-- Dimensions of the determinant tensor batched over two columns. -/
abbrev Shape (i : Fin 3) := Fin (match i.val with | 0 => 3 | _ + 1 => 6)

abbrev CrossTensor (K : Type*) := Tensor K (Fin 3) Shape

/-- Input/output matrix entries use row-major ordering (row * 2 + column). -/
def row (b : Fin 6) : Fin 3 := ⟨b.val / 2, by omega⟩
def col (b : Fin 6) : ℕ := b.val % 2

/-- Levi-Civita symbol, with ε(0,1,2)=1. -/
def eps {K : Type*} [Ring K] (a b c : Fin 3) : K :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
      (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 2) then -1 else 0

def coord (a : Fin 3) (b c : Fin 6) : (i : Fin 3) → Shape i :=
  Fin.cases (motive := Shape) a ![b, c]

@[simp] theorem coord_zero (a : Fin 3) (b c : Fin 6) : coord a b c 0 = a := rfl
@[simp] theorem coord_one (a : Fin 3) (b c : Fin 6) : coord a b c 1 = b := rfl
@[simp] theorem coord_two (a : Fin 3) (b c : Fin 6) : coord a b c 2 = c := rfl

def factors {K : Type*} (a : Fin 3 → K) (b c : Fin 6 → K) :
    (i : Fin 3) → Shape i → K :=
  Fin.cases (motive := fun i => Shape i → K) a ![b, c]

@[simp] theorem pure_factors_apply {K : Type*} [CommMonoid K]
    (a : Fin 3 → K) (b c : Fin 6 → K) (x : (i : Fin 3) → Shape i) :
    Tensor.pure (factors a b c) x = a (x 0) * b (x 1) * c (x 2) := by
  rw [Tensor.pure, Fin.prod_univ_three]
  rfl

@[simp] theorem pure_coord_apply {K : Type*} [CommMonoid K]
    (v : (i : Fin 3) → Shape i → K) (a : Fin 3) (b c : Fin 6) :
    Tensor.pure v (coord a b c) = v 0 a * v 1 b * v 2 c := by
  rw [Tensor.pure, Fin.prod_univ_three]
  rfl

/-- Tensor for multiplying a 3×3 cross-product (alternating) matrix by a 3×2 matrix. -/
def tensor (K : Type*) [Ring K] : CrossTensor K := fun x =>
  if col (x 1) = col (x 2) then eps (x 0) (row (x 1)) (row (x 2)) else 0

@[simp] theorem tensor_coord {K : Type*} [Ring K] (a : Fin 3) (b c : Fin 6) :
    tensor K (coord a b c) = (if col b = col c then eps a (row b) (row c) else 0) := rfl

/-- A cleared-denominator certificate supplies a genuine decomposition. -/
theorem rankLE_of_scaled_certificate {K : Type*} [Field K] {r : ℕ}
    (d : K) (hd : d ≠ 0) (w : Fin r → K) (A : Fin r → Fin 3 → K)
    (B C : Fin r → Fin 6 → K)
    (h : ∀ a b c, (∑ j, w j * A j a * B j b * C j c) =
      d * tensor K (coord a b c)) : (tensor K).RankLE r := by
  refine ⟨fun j => d⁻¹ * w j, fun j => factors (A j) (B j) (C j), ?_⟩
  funext x
  have hx : tensor K (coord (x 0) (x 1) (x 2)) = tensor K x := rfl
  calc
    tensor K x = d⁻¹ * (d * tensor K x) := by field_simp [hd]
    _ = d⁻¹ * (∑ j, w j * A j (x 0) * B j (x 1) * C j (x 2)) := by
      rw [h (x 0) (x 1) (x 2), hx]
    _ = ∑ j, (d⁻¹ * w j) * Tensor.pure (factors (A j) (B j) (C j)) x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pure_factors_apply]
      ring

end Lemmata.BatchedCrossProduct
