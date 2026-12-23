module
public import Lemmata.LogarithmicLinearOracleComplexity.Invariants
public import Lemmata.LogarithmicLinearOracleComplexity.Vendor.Grunbaum.Main
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Grünbaum's sharp centroid theorem supplies the depth required for PDL.
The vendor files use Euclidean dimension d+1. The public PDL statements use
the actual dimension and allow any normalization of additive Haar measure. -/
@[expose] public section
noncomputable section
open Lemmata.LogarithmicLinearOracleComplexity.Grunbaum MeasureTheory Set Real Module
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL

/-- The sharp finite-dimensional constant is at least 1/e. -/
theorem grunbaumConstant_ge_exp_neg_one (d : ℕ) : exp (-1) ≤ grunbaumConstant d := by
  let t : ℝ := ((d+1 : ℕ) : ℝ) / (d+2 : ℕ)
  have ht : 0 < t := by unfold t; positivity
  change exp (-1) ≤ t^(d+1)
  apply (Real.log_le_log_iff (exp_pos _) (by positivity)).mp
  rw [Real.log_exp, Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  have he : ((d+1 : ℕ) : ℝ) * (t⁻¹-1) = 1 := by
    unfold t
    rw [inv_div]
    push_cast
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (d+1))]

/-- In coordinates the centroid itself satisfies both halfspace bounds.
Grünbaum handles nonzero normals. For the zero normal both sides are all of X. -/
theorem centroidDepth {d : ℕ} (p : Parameters) (hb : p.β ≤ grunbaumConstant d)
    (C : FullDimensionalConvexBody d) :
    Center volume p (C : Set (Euc d)) C.centroid := by
  let X := (C : Set (Euc d))
  have hpos : 0 < volume.real X := ENNReal.toReal_pos C.volume_ne_zero C.volume_ne_top
  have hm : C.centroid ∈ X := by
    exact C.convex.set_average_mem C.isClosed C.volume_ne_zero C.volume_ne_top
      (ae_restrict_mem C.isClosed.measurableSet)
      (continuous_id.continuousOn.integrableOn_compact C.isCompact)
  have left (u : Euc d) :
      p.β*volume.real X ≤ volume.real (X ∩ {y | ⟪u,y⟫ ≤ ⟪u,C.centroid⟫}) := by
    by_cases h : u = 0
    · simp [h]
      exact mul_le_of_le_one_left hpos.le (by linarith [p.half])
    let L := (InnerProductSpace.toDual ℝ (Euc d)) u
    have hn : L ≠ 0 := (map_ne_zero_iff _ (InnerProductSpace.toDual ℝ (Euc d)).injective).mpr h
    have hh := hb.trans
      (grunbaum_centroid_halfspace_functional C L hn (L C.centroid) le_rfl)
    rw [halfspaceVolumeRatio,ENNReal.toReal_div] at hh
    exact (le_div_iff₀ hpos).mp hh
  refine ⟨hm,left,fun u => ?_⟩
  simpa only [inner_neg_left,neg_le_neg_iff] using left (-u)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}

omit [FiniteDimensional ℝ E] in
/-- An orthonormal coordinate change scales all volumes by the same
positive factor, even when μ is not normalized as Euclidean volume. -/
private theorem coordinateVolumes {d : ℕ} (e : E ≃ₗᵢ[ℝ] Euc d) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set (Euc d), μ.real (e ⁻¹' S) = c * volume.real S := by
  let ν := μ.map e
  have : ν.IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  have hp := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume
  refine ⟨ν.addHaarScalarFactor volume,by exact_mod_cast hp,fun S => ?_⟩
  have h : ν S = μ (e ⁻¹' S) := e.toMeasurableEquiv.measurableEmbedding.map_apply μ S
  have hs := congrArg (fun m : Measure (Euc d) => m S) (Measure.isAddLeftInvariant_eq_smul ν volume)
  rw [measureReal_def,← h,hs,
      Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]
  rfl

/-- Dimension-independent depth for every body to which PDL applies,
including its direction bodies and all regions obtained after cuts. -/
theorem centersOfGrunbaum (hd : finrank ℝ E = p.d) (hb : p.β ≤ exp (-1)) :
    Centers μ p := by
  obtain ⟨d,h⟩ := Nat.exists_eq_succ_of_ne_zero (hd.symm ▸ p.dim : 0 < finrank ℝ E).ne'
  let e : E ≃ₗᵢ[ℝ] Euc d := by
    unfold Euc
    rw [← Nat.succ_eq_add_one,← h]
    exact (stdOrthonormalBasis ℝ E).repr
  obtain ⟨c,hc,scale⟩ := coordinateVolumes e μ
  intro X hx
  have hpre := preimage_image_eq X e.injective
  have vol := scale (e '' X)
  rw [hpre] at vol
  have hy : Solid volume (e '' X) := by
    refine ⟨hx.compact.image e.continuous,hx.convex.linear_image e.toLinearEquiv.toLinearMap,?_⟩
    exact pos_of_mul_pos_right (vol ▸ hx.pos : 0 < c * volume.real (e '' X)) hc.le
  let C : FullDimensionalConvexBody d := ⟨e '' X,hy.convex,hy.compact,hy.inside⟩
  have hcenter := centroidDepth p (hb.trans (grunbaumConstant_ge_exp_neg_one d)) C
  have mem : C.centroid ∈ e '' X := hcenter.mem
  obtain ⟨z,hz,hz'⟩ := mem
  have left (u : E) : p.β*μ.real X ≤ μ.real (X ∩ {y | ⟪u,y⟫ ≤ ⟪u,z⟫}) := by
    have hl : p.β*volume.real (e '' X) ≤
        volume.real (e '' X ∩ {y | ⟪e u,y⟫ ≤ ⟪e u,C.centroid⟫}) := hcenter.left (e u)
    have hs := scale (e '' X ∩ {y | ⟪e u,y⟫ ≤ ⟪e u,C.centroid⟫})
    rw [preimage_inter,hpre] at hs
    have eq : e ⁻¹' {y | ⟪e u,y⟫ ≤ ⟪e u,C.centroid⟫} = {y | ⟪u,y⟫ ≤ ⟪u,z⟫} := by
      ext y
      simp only [mem_preimage,mem_ofPred_eq,← hz',e.inner_map_map]
    rw [eq] at hs
    rw [hs,vol,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl hc.le
  refine ⟨z,hz,left,fun u => ?_⟩
  simpa only [inner_neg_left,neg_le_neg_iff] using left (-u)

/-- The depth is constant across all positive dimensions and both versions
of the archive test. The dimension argument is the actual dimension. -/
def centroidParameters (d : ℕ) (hd : 0 < d) (relaxed : Bool := false) : Parameters where
  d := d
  β := exp (-1)
  dim := hd
  depth := exp_pos _
  half := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  relaxed := relaxed

section
variable {C : Set E} {f : E → ℝ} {x : E} {D G ε : ℝ}
  (hd : 0 < finrank ℝ E) (hD : 0 < D) (hG : 0 < G)
  (hk : IsCompact C) (hc : Convex ℝ C) (hx : x ∈ C)
  (hdiam : ∀ a ∈ C, ‖x-a‖ ≤ D)
  (oracle : ∀ a ∈ C, ∃ g, Supports f C a g ∧ ‖g‖ ≤ G)

/-- Build the PDL instance from the optimization problem alone. In particular
the input contains no center routine or depth hypothesis. -/
def centroidData (μ : Measure E) [μ.IsAddHaarMeasure] (relaxed : Bool := false) :
    Data μ (centroidParameters (finrank ℝ E) hd relaxed) where
  dim := rfl
  C := C
  f := f
  x := x
  D := D
  G := G
  hd := hD
  hg := hG
  compact := hk
  convex := hc
  start := hx
  diam := hdiam
  oracle := oracle
  centers := centersOfGrunbaum rfl le_rfl


end
end Lemmata.LogarithmicLinearOracleComplexity.PDL
