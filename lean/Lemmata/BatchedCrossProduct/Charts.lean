module

public import Lemmata.BatchedCrossProduct.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

set_option autoImplicit false

namespace Lemmata.BatchedCrossProduct

open Matrix

variable {K : Type*} [Field K]

/-- Two vectors can be written as cross products with the same second factor.
The dimension argument also applies to proportional vectors and in isotropic planes. -/
theorem common_chart (a b : Fin 3 → K) :
    ∃ p q n, p ⨯₃ n = a ∧ q ⨯₃ n = b := by
  classical
  let M : Matrix (Fin 3) (Fin 3) K := ![a,b,0]
  have hd : M.det = 0 := by rw [det_fin_three]; simp [M]
  obtain ⟨n, hn, h⟩ := M.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let k : Fin 3 → K := Pi.single i (n i)⁻¹
  have hk : k ⬝ᵥ n = 1 := by simp [k, hi]
  have ha : a ⬝ᵥ n = 0 := congrFun h 0
  have hb : b ⬝ᵥ n = 0 := congrFun h 1
  exact ⟨k ⨯₃ a, k ⨯₃ b, n, by simp [cross_cross_eq_smul_sub_smul, hk, ha],
    by simp [cross_cross_eq_smul_sub_smul, hk, hb]⟩

end Lemmata.BatchedCrossProduct
