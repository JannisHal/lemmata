module
public import Lemmata.LogarithmicLinearOracleComplexity.Extension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Module
@[expose] public section
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]


def stretch (u : K) (a c : ℝ) : K →ₗ[ℝ] K :=
  a • (1 + LinearMap.toSpanSingleton ℝ K ((c/a-1) • u) ∘ₗ innerₗ K u)

variable {u : K} {a c n : ℝ}
omit [FiniteDimensional ℝ K] in
theorem stretch_apply (ha : 0 < a) (c : ℝ) (u v : K) :
    stretch u a c v = a • v + ((c-a)*⟪u,v⟫) • u := by
  change a • (v + ⟪u,v⟫ • ((c/a-1) • u)) = _
  rw [smul_add,smul_smul,smul_smul]
  congr 2
  field_simp

theorem detStretch (hu : ‖u‖ = 1) (_ha : 0 < a) (c : ℝ) :
    (stretch u a c).det = a^finrank ℝ K * (c/a) := by
  let v := finBasis ℝ K
  let w := Basis.singleton Unit ℝ
  let f := LinearMap.toSpanSingleton ℝ K ((c/a-1) • u)
  let g := innerₗ K u
  have eq : LinearMap.det (1 + f ∘ₗ g) = LinearMap.det (1 + g ∘ₗ f) := by
    rw [← LinearMap.det_toMatrix v,← LinearMap.det_toMatrix w,map_add,map_add,
      LinearMap.toMatrix_one,LinearMap.toMatrix_one,LinearMap.toMatrix_comp v w v,
      LinearMap.toMatrix_comp w v w,Matrix.det_one_add_mul_comm]
  unfold stretch
  rw [LinearMap.det_smul,eq,LinearMap.det_ring]
  change _ * (1 + ⟪u,(1:ℝ) • ((c/a-1) • u)⟫) = _
  rw [one_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  ring

theorem symmetric (ha : 0 < a) (u : K) (c : ℝ) :
    LinearMap.adjoint (stretch u a c) = stretch u a c := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.adjoint_inner_left,stretch_apply ha,stretch_apply ha,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm u x]
  ring

def transverse (n : ℝ) := √(n^2/(n^2-1))
def axial (n : ℝ) := n/(n+1)
theorem factors (hn : 1 < n) :
    0 < transverse n ∧ 0 < axial n ∧ (transverse n)^2 = n^2/(n^2-1) := by
  have hn' : 0 < n := by linarith
  have hs : 0 < n^2-1 := by nlinarith
  unfold transverse axial
  exact ⟨by positivity,by positivity,sq_sqrt (by positivity)⟩

omit [FiniteDimensional ℝ K] in
theorem covariance (hn : 1 < n) (hu : ‖u‖ = 1) (x y : K) :
    let S := stretch u (transverse n) (axial n)
    ⟪S x,S y⟫ = n^2/(n^2-1)*(⟪x,y⟫ - 2/(n+1)*⟪u,x⟫*⟪u,y⟫) := by
  obtain ⟨ha,hc,hs⟩ := factors hn
  have h₁ : 0 < n+1 := by linarith
  have h₂ : 0 < n^2-1 := by nlinarith
  have h : (axial n)^2 = n^2/(n^2-1)*(1-2/(n+1)) := by
    unfold axial
    field_simp
    ring
  intro S
  unfold S
  simp only [stretch_apply ha,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hu,real_inner_comm u x]
  linear_combination (⟪x,y⟫ - ⟪u,x⟫*⟪u,y⟫)*hs + ⟪u,x⟫*⟪u,y⟫*h

omit [FiniteDimensional ℝ K] in
theorem halfBall (hn : 1 < n) (hu : ‖u‖ = 1) {v : K} (hv : ‖v‖ ≤ 1) (h : ⟪u,v⟫ ≤ 0) :
    ∃ w : K, ‖w‖ ≤ 1 ∧ stretch u (transverse n) (axial n) w =
      v + (1/(n+1)) • u := by
  obtain ⟨ha,hc,hs⟩ := factors hn
  let a := transverse n
  let c := axial n
  let t := ⟪u,v⟫
  let k := (t+1/(n+1))/c - t/a
  let w := a⁻¹ • v + k • u
  have H : 0 < a := ha
  have C : 0 < c := hc
  have h₁ : 0 < n+1 := by linarith
  have h₂ : 0 < n^2-1 := by nlinarith
  have h₃ : 0 < n := by linarith
  have hw : ⟪u,w⟫ = (t+1/(n+1))/c := by
    unfold w
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    unfold k t
    ring
  refine ⟨w,?_,?_⟩
  · have eq : ‖w‖^2 = (‖v‖^2-t^2)/a^2 + ((t+1/(n+1))/c)^2 := by
      rw [← real_inner_self_eq_norm_sq]
      unfold w
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq u,real_inner_self_eq_norm_sq v,hu,real_inner_comm u v]
      unfold k t
      ring
    have low : -1 ≤ t := by
      have := (abs_le.mp (abs_real_inner_le_norm u v)).1
      unfold t
      rw [hu] at this
      linarith
    have aux : (1-t^2)/a^2 + ((t+1/(n+1))/c)^2 = 1+2*(n+1)*t*(t+1)/n^2 := by
      unfold a c axial
      rw [hs]
      field_simp
      ring
    have neg : 2*(n+1)*t*(t+1)/n^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (by linarith)) (by positivity)
    have le : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
    have step := div_le_div_of_nonneg_right (sub_le_sub le (le_refl (t^2))) (sq_nonneg a)
    nlinarith
  · rw [stretch_apply ha,hw]
    change a • (a⁻¹ • v + k • u) + ((c-a)*_) • u = _
    rw [smul_add,smul_inv_smul₀ H.ne',smul_smul,add_assoc,← add_smul]
    congr 2
    unfold k
    field_simp
    ring
end Lemmata.LogarithmicLinearOracleComplexity.Ell
