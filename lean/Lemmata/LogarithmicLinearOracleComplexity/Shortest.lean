module
public import Lemmata.LogarithmicLinearOracleComplexity.Shape
@[expose] public section
noncomputable section
open Real Module Set MeasureTheory
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

namespace Box
variable (I Q : Box K)

def ratio (x : K) := ‖I.B x‖ / ‖Q.B x‖

/-- The selected covector has unit final width. -/
structure Shortest (h : K) : Prop where
  normalized : 2*‖Q.B h‖ = 1
  bound : ∀ x, ‖I.B x‖ ≤ (2*‖I.B h‖)*‖Q.B x‖

theorem select [Nontrivial K] : ∃ h, I.Shortest Q h := by
  let S := Metric.sphere (0:K) 1
  have nz (x : K) (hx : x ∈ S) : x ≠ 0 := by
    intro he
    simp [S,he] at hx
  have cont : ContinuousOn (I.ratio Q) S :=
    I.B.continuous_of_finiteDimensional.norm.continuousOn.div
      Q.B.continuous_of_finiteDimensional.norm.continuousOn
      fun x hx => norm_ne_zero_iff.mpr (Q.nonzero (nz x hx))
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) cont
  have hp := norm_pos_iff.mpr (Q.nonzero (nz _ hv))
  let h := (1/(2*‖Q.B v‖)) • v
  have hn (A : Box K) : ‖A.B h‖ = (1/(2*‖Q.B v‖))*‖A.B v‖ := by
    rw [show h = _ from rfl, map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine ⟨h,⟨by rw [hn]; field_simp,?_⟩⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have hq := norm_pos_iff.mpr (Q.nonzero hx)
  have hy : ‖x‖⁻¹ • x ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hx'.ne']
  have hb : I.ratio Q (‖x‖⁻¹ • x) ≤ I.ratio Q v := hm hy
  simp only [ratio,map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹)] at hb
  rw [hn]
  field_simp at hb ⊢
  linarith

variable {I Q} {h : K}
omit [FiniteDimensional ℝ K] in
theorem Shortest.ne (s : I.Shortest Q h) : h ≠ 0 := by
  intro he
  have := s.normalized
  simp [he] at this

theorem Shortest.width (s : I.Shortest Q h) : 0 < 2*‖I.B h‖ :=
  mul_pos two_pos (norm_pos_iff.mpr (I.nonzero s.ne))

/-- The Rayleigh quotient comparison implies the generalized eigen-equation
by testing the nonnegative quadratic form on x + t h. -/
theorem Shortest.eigen (s : I.Shortest Q h) :
    Q.shape h = ((2*‖I.B h‖)^2)⁻¹ • I.shape h := by
  let w := 2*‖I.B h‖
  have hw : 0 < w := s.width
  apply ext_inner_right ℝ
  intro x
  rw [real_inner_smul_left,shape,shape,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_left,
    eq_comm,← div_eq_inv_mul, div_eq_iff (pow_ne_zero 2 s.width.ne'),mul_comm ⟪Q.B h,Q.B x⟫]
  let d := w^2*⟪Q.B h,Q.B x⟫ - ⟪I.B h,I.B x⟫
  let c := w^2*‖Q.B x‖^2 - ‖I.B x‖^2
  have eq : w^2*‖Q.B h‖^2 = ‖I.B h‖^2 := by
    have e : w*‖Q.B h‖ = ‖I.B h‖ := by
      unfold w
      linear_combination ‖I.B h‖ * s.normalized
    rw [← mul_pow,e]
  have aux (t : ℝ) : 0 ≤ c + 2*t*d := by
    have le := pow_le_pow_left₀ (norm_nonneg _) (s.bound (t • h + x)) 2
    rw [mul_pow,map_add,map_add,map_smul,map_smul,norm_add_sq_real,norm_add_sq_real,
      real_inner_smul_left,real_inner_smul_left,norm_smul,norm_smul,mul_pow,mul_pow,
      Real.norm_eq_abs,sq_abs,mul_pow |t|,sq_abs] at le
    unfold c d w
    unfold w at eq
    linarith [congrArg (fun z => t^2*z) eq]
  by_contra he
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have hh := aux ((-1-c)/(2*d))
  have hcancel : 2*((-1-c)/(2*d))*d = -1-c := by field_simp
  rw [hcancel] at hh
  · linarith

theorem Shortest.le_eigenvalue (s : I.Shortest Q h) {v : K} (hv : v ≠ 0)
    {m : ℝ} (eq : Q.shape v = m • I.shape v) : ((2*‖I.B h‖)^2)⁻¹ ≤ m := by
  have he : ‖Q.B v‖^2 = m*‖I.B v‖^2 := by
    rw [← Q.quadratic,eq,real_inner_smul_right,I.quadratic]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (s.bound v) 2
  rw [mul_pow,he] at hb
  rw [inv_le_iff_one_le_mul₀ (pow_pos s.width 2)]
  exact le_of_mul_le_mul_right (by rw [one_mul,mul_comm m,mul_assoc]; exact hb)
    (pow_pos (norm_pos_iff.mpr (I.nonzero hv)) 2)

theorem Shortest.mean (s : I.Shortest Q h) :
    I.V - Q.V ≤ finrank ℝ K * log (2*‖I.B h‖) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.addHaar
  let U := Metric.closedBall (0:K) 1
  let w := 2*‖I.B h‖
  have hw : 0 < w := s.width
  let e := Q.B.equivOfDetNeZero Q.nz
  let L := I.B ∘ₗ e.symm.toLinearMap
  have incl : L '' U ⊆ Metric.closedBall (0:K) w := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    have he : Q.B (e.symm x) = x := e.apply_symm_apply x
    exact (s.bound (e.symm x)).trans (by rw [he]; exact mul_le_of_le_one_right hw.le hx)
  have hv := measureReal_mono (μ := μ) incl (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_def,μ.addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← measureReal_def,μ.addHaar_real_closedBall _ hw.le] at hv
  unfold U at hv
  rw [μ.addHaar_real_closedBall _ zero_le_one,one_pow,one_mul] at hv
  have hp : 0 < μ.real (Metric.ball (0:K) 1) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos μ ⟨0,Metric.mem_ball_self zero_lt_one⟩).ne'
    (ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall))
  have hl := le_of_mul_le_mul_right hv hp
  unfold L at hl
  rw [LinearMap.det_comp,LinearEquiv.det_coe_symm,abs_mul,abs_inv] at hl
  change |I.B.det| * |Q.B.det|⁻¹ ≤ w^finrank ℝ K at hl
  rw [← div_eq_mul_inv] at hl
  have lg := log_le_log (div_pos (abs_pos.mpr I.nz) (abs_pos.mpr Q.nz)) hl
  rw [log_div (abs_ne_zero.mpr I.nz) (abs_ne_zero.mpr Q.nz),log_pow] at lg
  exact lg
end Box
end Lemmata.LogarithmicLinearOracleComplexity.Ell
