module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace Lemmata.BatchedCrossProduct

/-- Row-major transpose permutes entries by three disjoint transpositions. -/
def tracePerm : Equiv.Perm (Fin 9) :=
  Equiv.swap 1 3 * Equiv.swap 2 6 * Equiv.swap 5 7

def traceMetric (K : Type*) [Ring K] : Matrix (Fin 9) (Fin 9) K :=
  (1 : Matrix (Fin 9) (Fin 9) K).submatrix tracePerm id

theorem det_traceMetric {K : Type*} [CommRing K] : (traceMetric K).det = -1 := by
  rw [traceMetric, Matrix.det_permute]
  norm_num [tracePerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]

def gramTarget (K : Type*) [Field K] : Matrix (Fin 9) (Fin 9) K :=
  fun i j => if i = j then 1 else 1/4

/-- The determinant of a constant-off-diagonal Gram matrix, via the matrix
    determinant lemma instead of expanding 9! permutations. -/
theorem det_gramTarget {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) : (gramTarget K).det = 3*(3/4)^8 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2*2 by ring]
    exact mul_ne_zero h2 h2
  let A : Matrix (Fin 9) (Fin 1) K := fun _ _ => 1/3
  let B : Matrix (Fin 1) (Fin 9) K := fun _ _ => 1
  have hg : gramTarget K = (3/4 : K) • ((1 : Matrix (Fin 9) (Fin 9) K) + A*B) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply]
    by_cases h : i = j <;>
      simp [gramTarget, A, B, Matrix.one_apply, h] <;>
      field_simp [h3,h4]
    all_goals ring
  have hsmall : (1 + B*A : Matrix (Fin 1) (Fin 1) K) = !![4] := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply]
    fin_cases i
    fin_cases j
    simp [A, B]
    field_simp [h3]
    ring
  rw [hg, Matrix.det_smul, Matrix.det_one_add_mul_comm, hsmall]
  simp
  field_simp [h4]

def flatten3 {K : Type*} (Q : Fin 9 → Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 9) (Fin 9) K :=
  fun i k => Q i ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩

/-- The trace pairing is the transpose permutation form in matrix-unit coordinates. -/
theorem trace_gram_factor {K : Type*} [CommRing K]
    (Q : Fin 9 → Matrix (Fin 3) (Fin 3) K) :
    (fun i j => Matrix.trace (Q i * Q j)) =
      flatten3 Q * traceMetric K * (flatten3 Q).transpose := by
  ext i j
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ,
    traceMetric, tracePerm, Equiv.swap_apply_def,
    Matrix.submatrix_apply, Matrix.one_apply, Matrix.transpose_apply, flatten3]
  ring

/-- The last algebraic step in the field obstruction. No ordering of K is used. -/
theorem root_of_trace_gram {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (Q : Fin 9 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ i j, Matrix.trace (Q i * Q j) = if i = j then 1 else 1/4) :
    ∃ s : K, 3 * s^2 + 1 = 0 := by
  have hG : (fun i j => Matrix.trace (Q i * Q j)) = gramTarget K := by
    funext i j
    exact h i j
  have heq : gramTarget K = flatten3 Q * traceMetric K * (flatten3 Q).transpose :=
    hG.symm.trans (trace_gram_factor Q)
  have hd := congrArg Matrix.det heq
  rw [det_gramTarget h2 h3, Matrix.det_mul, Matrix.det_mul,
    det_traceMetric, Matrix.det_transpose] at hd
  let d : K := (flatten3 Q).det
  have he : -d^2 = 3*(3/4)^8 := by
    dsimp [d]
    linear_combination -hd
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2*2 by ring]
    exact mul_ne_zero h2 h2
  let z : K := 3*(3/4)^4
  have hz : z ≠ 0 := mul_ne_zero h3 (pow_ne_zero _ (div_ne_zero h3 h4))
  have hp : 3*d^2 + z^2 = 0 := by
    dsimp [z]
    linear_combination -3*he
  refine ⟨d/z, ?_⟩
  calc
    3*(d/z)^2+1 = (3*d^2+z^2)/z^2 := by field_simp [hz]
    _ = 0 := by rw [hp,zero_div]

end Lemmata.BatchedCrossProduct
