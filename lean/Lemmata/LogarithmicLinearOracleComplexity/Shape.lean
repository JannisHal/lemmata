module
public import Lemmata.LogarithmicLinearOracleComplexity.Stretch
public import Lemmata.LogarithmicLinearOracleComplexity.Volume
@[expose] public section
noncomputable section
open Real Module Set MeasureTheory
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

/-- Dual factor B. The chart uses Bᵀ and the shape is BᵀB. -/
structure Box (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  center : K
  B : K →ₗ[ℝ] K
  nz : B.det ≠ 0

namespace Box
variable (Q : Box K)
def shape (x : K) := LinearMap.adjoint Q.B (Q.B x)
def chart (v : K) := Q.center + LinearMap.adjoint Q.B v
def carrier := Q.chart '' Metric.closedBall 0 1
def V := log |Q.B.det|
def normal (e : K) := radial 1 (Q.B e)
def bump (e : K) := LinearMap.adjoint Q.B (Q.normal e)

theorem compact : IsCompact Q.carrier :=
  (isCompact_closedBall _ _).image (continuous_const.add
    (LinearMap.adjoint Q.B).continuous_of_finiteDimensional)

theorem nonzero {x : K} (h : x ≠ 0) : Q.B x ≠ 0 :=
  fun hz => h ((Q.B.equivOfDetNeZero Q.nz).injective (hz.trans (map_zero Q.B).symm))

theorem norm_normal {e : K} (he : e ≠ 0) : ‖Q.normal e‖ = 1 := by
  simp [normal,radial,norm_smul,Q.nonzero he]

theorem quadratic (x : K) : ⟪x,Q.shape x⟫ = ‖Q.B x‖^2 := by
  rw [shape,LinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem positiveDefinite {x : K} (hx : x ≠ 0) : 0 < ⟪x,Q.shape x⟫ := by
  rw [Q.quadratic]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (Q.nonzero hx))

theorem displacement (e : K) : Q.bump e = (1/√⟪e,Q.shape e⟫) • Q.shape e := by
  rw [Q.quadratic,sqrt_sq (norm_nonneg _),bump,normal,radial,map_smul,shape]

theorem support (e : K) : IsGreatest ((fun x => ⟪e,x-Q.center⟫) '' Q.carrier)
    (√⟪e,Q.shape e⟫) := by
  rw [Q.quadratic,sqrt_sq (norm_nonneg _)]
  constructor
  · refine ⟨_,⟨Q.normal e,?_,rfl⟩,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]; exact radial_norm zero_le_one _
    · simp only [chart,add_sub_cancel_left,LinearMap.adjoint_inner_right,normal]
      rw [real_inner_comm,radial_inner,one_mul]
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hv
    simp only [chart,add_sub_cancel_left,LinearMap.adjoint_inner_right]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

theorem volume [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] :
    μ.real Q.carrier = |Q.B.det| * μ.real (Metric.closedBall (0:K) 1) := by
  have he : LinearMap.det (LinearMap.adjoint Q.B) = Q.B.det := by
    let b := stdOrthonormalBasis ℝ K
    rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]
  rw [carrier,show Q.chart = (fun x => Q.center+x) ∘ (LinearMap.adjoint Q.B) from rfl,
    image_comp,image_add_left,measureReal_def,measure_preimage_add,μ.addHaar_image_linearMap,
    he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

variable {n : ℝ} (hn : 1 < n) {e : K} (he : e ≠ 0)

def next (hn : 1 < n) (he : e ≠ 0) : Box K where
  center := Q.center - (1/(n+1)) • Q.bump e
  B := stretch (Q.normal e) (transverse n) (axial n) ∘ₗ Q.B
  nz := by
    obtain ⟨ha,hc,_⟩ := factors hn
    rw [LinearMap.det_comp,detStretch (Q.norm_normal he) ha]
    exact mul_ne_zero (by positivity) Q.nz

theorem update (x : K) :
    (Q.next hn he).shape x =
      (n^2/(n^2-1)) • (Q.shape x - (2/(n+1)*⟪Q.bump e,x⟫) • Q.bump e) := by
  apply ext_inner_right ℝ
  intro y
  simp only [shape,next,LinearMap.adjoint_inner_left,LinearMap.comp_apply,real_inner_smul_left,
    inner_sub_left,bump]
  rw [covariance hn (Q.norm_normal he)]

theorem logUpdate (hd : (finrank ℝ K : ℝ) = n) :
    (Q.next hn he).V - Q.V =
      log (n/(n+1)) + (n-1)/2 * log (n^2/(n^2-1)) := by
  obtain ⟨ha,hc,hs⟩ := factors hn
  simp only [V,next,LinearMap.det_comp,detStretch (Q.norm_normal he) ha]
  rw [abs_mul,abs_of_pos (by positivity : 0 < transverse n ^ finrank ℝ K * (axial n / transverse n)),
    log_mul (by positivity) (abs_ne_zero.mpr Q.nz),log_mul (by positivity) (by positivity),
    log_pow,log_div hc.ne' ha.ne',hd,← hs,log_pow]
  unfold axial
  push_cast
  ring

theorem retains {v : K} (hv : ‖v‖ ≤ 1) (h : ⟪Q.B e,v⟫ ≤ 0) :
    Q.chart v ∈ (Q.next hn he).carrier := by
  have ht : ⟪Q.normal e,v⟫ ≤ 0 := by
    rw [normal,radial,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  obtain ⟨w,hw,eq⟩ := halfBall hn (Q.norm_normal he) hv ht
  refine ⟨w,by rwa [Metric.mem_closedBall,dist_zero_right],?_⟩
  simp only [chart,next,LinearMap.adjoint_comp,LinearMap.comp_apply,
    symmetric (factors hn).1,eq,map_add,map_smul,bump]
  abel
end Box
end Lemmata.LogarithmicLinearOracleComplexity.Ell
