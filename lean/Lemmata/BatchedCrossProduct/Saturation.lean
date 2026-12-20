module

public import Lemmata.BatchedCrossProduct.Koszul
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Lemmata.TensorRank

namespace Lemmata.BatchedCrossProduct

/-- Saturation of an additive matrix rank bound forces block orthogonality:
if an invertible matrix `F = ∑ i, U i * V i` is a sum of factorizations whose
inner dimensions sum to `Fintype.card α`, then `V i * F⁻¹ * U i = 1` and
`V i * F⁻¹ * U j = 0` for `i ≠ j`. -/
theorem block_orthogonality {K : Type*} [Field K]
    {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {d : ι → ℕ} (hc : Fintype.card α = ∑ i, d i)
    (F F_inv : Matrix α α K) (hinv : F * F_inv = 1)
    (U : ∀ i, Matrix α (Fin (d i)) K) (V : ∀ i, Matrix (Fin (d i)) α K)
    (hsum : F = ∑ i, U i * V i) :
    (∀ i, (V i * F_inv) * U i = 1) ∧
    (∀ i j, i ≠ j → (V i * F_inv) * U j = 0) := by
  let Uall : Matrix α (Σ i, Fin (d i)) K := fun x p => U p.1 x p.2
  let Vall : Matrix (Σ i, Fin (d i)) α K := fun p y => V p.1 p.2 y
  have hUV : F = Uall * Vall := by
    ext x y
    rw [hsum, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Uall, Vall, Matrix.mul_apply]
  have hcard : Fintype.card α = Fintype.card (Σ i, Fin (d i)) := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hc
  have hrev : (Vall * F_inv) * Uall = 1 := by
    apply (Matrix.mul_eq_one_comm_of_card_eq α (Σ i, Fin (d i)) K hcard).mp
    rw [← Matrix.mul_assoc, ← hUV, hinv]
  constructor
  · intro i
    ext k l
    have h := congrFun (congrFun hrev ⟨i, k⟩) ⟨i, l⟩
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mul_apply, Matrix.one_apply, Uall, Vall, Sigma.mk.inj_iff, heq_eq_eq,
      true_and] at h ⊢
    exact h
  · intro i j hij
    ext k l
    have h := congrFun (congrFun hrev ⟨i, k⟩) ⟨j, l⟩
    have hne : (⟨i, k⟩ : Σ m, Fin (d m)) ≠ ⟨j, l⟩ := fun heq => hij (congrArg Sigma.fst heq)
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.zero_apply, Uall, Vall, hne,
      ↓reduceIte] at h ⊢
    exact h

/-- The block form of the reverse identity, as the `18 = 9 × 2` specialization
    of `block_orthogonality`. -/
theorem saturated_block {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (U : Matrix FlatIndex (Fin 9 × Fin 2) K)
    (V : Matrix (Fin 9 × Fin 2) FlatIndex K)
    (hUV : flatten (tensor K) = U * V) (i j : Fin 9) :
    (blockV V i * inverse K) * blockU U j =
      (if i = j then 1 else 0) := by
  have hc : Fintype.card FlatIndex = ∑ _ : Fin 9, (2 : ℕ) := by
    simp [FlatIndex, Fintype.card_prod]
  have hsum : flatten (tensor K) = ∑ m : Fin 9, blockU U m * blockV V m := by
    rw [hUV]
    ext x y
    simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, blockU, blockV]
  have ⟨hdiag, hoff⟩ := block_orthogonality hc (flatten (tensor K)) (inverse K)
    (mul_inverse h2) (blockU U) (blockV V) hsum
  by_cases hij : i = j
  · subst hij
    simpa using hdiag i
  · simpa [hij] using hoff i j hij

set_option maxHeartbeats 4000000 in
/-- For an arbitrary tensor the trace functional has an integer coefficient 3.
    The inverse has been multiplied by 2 to remove all divisions. -/
theorem trace_scaled {K : Type*} [CommRing K] (S : CrossTensor K) :
    Matrix.trace (flatten S * inverse2 K) =
      3 * (∑ a : Fin 3, ∑ b : Fin 6, ∑ c : Fin 6,
        tensor K (coord a b c) * S (coord a b c)) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, flatten, inverse2,
    Fintype.sum_prod_type, Fin.sum_univ_succ, tensor_coord, eps, row, col]
  ring

theorem trace_inverse {K : Type*} [Field K] (S : CrossTensor K) :
    Matrix.trace (flatten S * inverse K) =
      (2 : K)⁻¹ * Matrix.trace (flatten S * inverse2 K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, inverse, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Each summand of a nine-term decomposition has Koszul trace 2. -/
theorem saturated_term_trace {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (w : Fin 9 → K) (v : Fin 9 → (i : Fin 3) → Shape i → K)
    (ht : tensor K = fun x => ∑ j, w j * Tensor.pure (v j) x) (i : Fin 9) :
    Matrix.trace (flatten (fun x => w i * Tensor.pure (v i) x) * inverse K) = 2 := by
  obtain ⟨U,V,hUV,hterm⟩ := factor_terms w v ht
  rw [hterm i, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hb := saturated_block h2 U V hUV i i
  simp only [↓reduceIte] at hb
  rw [hb, Matrix.trace_one]
  norm_num

/-- In characteristic three the trace functional vanishes identically,
    but equality in the lower bound would force trace 2. -/
theorem not_rankLE_nine_charThree {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) = 0) : ¬ (tensor K).RankLE 9 := by
  rintro ⟨w,v,ht⟩
  have h := saturated_term_trace h2 w v ht (0 : Fin 9)
  rw [trace_inverse, trace_scaled, h3, zero_mul, mul_zero] at h
  exact h2 h.symm

end Lemmata.BatchedCrossProduct
