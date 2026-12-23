module
public import Lemmata.LogarithmicLinearOracleComplexity.Benchmark
@[expose] public section
noncomputable section
open Real Module Set MeasureTheory
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

namespace Box
variable {I Q : Box K}

/-- The algorithm may use any minimizer of the generalized eigenproblem. -/
def LeastEigen (I Q : Box K) (v : K) :=
  v ≠ 0 ∧ ∃ m : ℝ, Q.shape v = m • I.shape v ∧
    ∀ x : K, x ≠ 0 → ∀ r : ℝ, Q.shape x = r • I.shape x → m ≤ r

def normalized (Q : Box K) (v : K) := (1/(2*√⟪v,Q.shape v⟫)) • v

theorem eigenExists [Nontrivial K] (I Q : Box K) : ∃ v, LeastEigen I Q v := by
  obtain ⟨v,hv⟩ := I.select Q
  exact ⟨v,hv.ne,_,hv.eigen,fun _ h _ he => hv.le_eigenvalue h he⟩

theorem LeastEigen.shortest [Nontrivial K] {v : K} (hv : LeastEigen I Q v) :
    I.Shortest Q (Q.normalized v) := by
  obtain ⟨u,hu⟩ := I.select Q
  obtain ⟨hn,m,hm,hmin⟩ := hv
  have he := le_antisymm (hmin _ hu.ne _ hu.eigen) (hu.le_eigenvalue hn hm)
  have heq : ‖Q.B v‖^2 = m*‖I.B v‖^2 := by
    rw [← Q.quadratic,hm,real_inner_smul_right,I.quadratic]
  rw [he,inv_mul_eq_div] at heq
  have hq := norm_pos_iff.mpr (Q.nonzero hn)
  have hw := hu.width
  have h : ‖Q.B v‖*(2*‖I.B u‖) = ‖I.B v‖ := by
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,heq,div_mul_cancel₀ _ (by positivity)]
  have scale (A : Box K) :
      ‖A.B (Q.normalized v)‖ = 1/(2*‖Q.B v‖)*‖A.B v‖ := by
    rw [normalized,Q.quadratic,sqrt_sq (norm_nonneg _),map_smul,norm_smul,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨by rw [scale]; field_simp,?_⟩
  intro x
  rw [scale,← h,show 2*(1/(2*‖Q.B v‖)*(‖Q.B v‖*(2*‖I.B u‖))) = 2*‖I.B u‖ by field_simp]
  exact hu.bound x
end Box

namespace Input
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (b : Input E) {ε : ℝ}


end Input
end Lemmata.LogarithmicLinearOracleComplexity.Ell
