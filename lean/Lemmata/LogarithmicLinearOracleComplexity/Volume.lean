module
public import Lemmata.LogarithmicLinearOracleComplexity.Counting
public import Lemmata.LogarithmicLinearOracleComplexity.Archive
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

/-! Slab estimate for Haar volume. Enlarge the slab by an arbitrarily
small amount before contracting, so boundary hyperplanes cause no overlap. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem scaleVolume (K : Set E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    μ.real ((fun v => x + t • v) '' K) = t ^ finrank ℝ E * μ.real K := by
  rw [show (fun v => x + t • v) = (fun v => x + v) ∘ (fun v => t • v) from rfl,
    image_comp, image_add_left, image_smul, measureReal_def, measure_preimage_add,
    μ.addHaar_smul_of_nonneg ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem slab {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X)
    (hd : 0 < finrank ℝ E) (F : E → ℝ) (hf : Continuous F)
    (aff : ∀ (x y : E) (t : ℝ), F (t • x + (1-t) • y) = t*F x + (1-t)*F y)
    {l u : E} (hl : l ∈ X) (hu : u ∈ X) (h₀ : F l = 0) (h₁ : F u = 1)
    (a : ℝ) {θ : ℝ} (ht : 0 ≤ θ) :
    μ.real (X ∩ {x | a ≤ F x ∧ F x ≤ a+θ}) ≤ finrank ℝ E * θ * μ.real X := by
  let S := X ∩ {x | a ≤ F x ∧ F x ≤ a+θ}
  have hs : IsCompact S := hk.inter_right
    ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const))
  have sub : S ⊆ X := inter_subset_left
  have hv := measureReal_mono (μ := μ) sub hk.measure_lt_top.ne
  have hn : 0 ≤ μ.real X := measureReal_nonneg
  have hdim : (1:ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  change μ.real S ≤ _
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz] at hv ⊢
    simpa using hv
  rw [mul_right_comm, mul_comm _ θ, ← div_le_iff₀ (show 0 < (finrank ℝ E : ℝ) * μ.real X by positivity)]
  apply le_of_forall_gt_imp_ge_of_dense
  intro t hθ
  rw [div_le_iff₀ (by positivity)]
  by_cases ht' : 1 ≤ t
  · have aux : 1 ≤ (finrank ℝ E : ℝ)*t := by nlinarith
    exact hv.trans (by nlinarith [mul_le_mul_of_nonneg_right aux hn])
  let m := a - (t-θ)/2
  let L := X ∩ {x | (1-t)*F x ≤ m}
  let U := X ∩ {x | m ≤ (1-t)*F x}
  have hL : IsCompact L := hk.inter_right (isClosed_le (hf.const_mul _) continuous_const)
  have hU : IsCompact U := hk.inter_right (isClosed_le continuous_const (hf.const_mul _))
  have cover : L ∪ U = X := by
    ext x
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      (le_total ((1-t)*F x) m).imp (And.intro hx) (And.intro hx)⟩
  let A := (fun x => t • l + (1-t) • x) '' L
  let B := (fun x => t • u + (1-t) • x) '' U
  have hA : IsCompact A := hL.image (by fun_prop)
  have hB : IsCompact B := hU.image (by fun_prop)
  have ha (x) (hx : x ∈ A) : x ∈ X ∧ F x < a := by
    obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hx
    refine ⟨hc hl hy (by linarith) (by linarith) (by ring), ?_⟩
    change (1-t)*F y ≤ a - (t-θ)/2 at hy'
    rw [aff,h₀]
    linarith
  have hb (x) (hx : x ∈ B) : x ∈ X ∧ a+θ < F x := by
    obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hx
    refine ⟨hc hu hy (by linarith) (by linarith) (by ring), ?_⟩
    change a - (t-θ)/2 ≤ (1-t)*F y at hy'
    rw [aff,h₁]
    linarith
  have hab : Disjoint A B := disjoint_left.mpr fun x hx hy =>
    (not_lt.mpr ht) (by linarith [(ha x hx).2,(hb x hy).2])
  have hs' : Disjoint (A ∪ B) S := disjoint_union_left.mpr
    ⟨disjoint_left.mpr fun x hx h => (ha x hx).2.not_ge h.2.1,
     disjoint_left.mpr fun x hx h => (hb x hx).2.not_ge h.2.2⟩
  have incl : (A ∪ B) ∪ S ⊆ X :=
    union_subset (union_subset (fun x h => (ha x h).1) (fun x h => (hb x h).1)) sub
  have bound := measureReal_mono (μ := μ) incl hk.measure_lt_top.ne
  rw [measureReal_union hs' hs.measurableSet (hA.union hB).measure_lt_top.ne hs.measure_lt_top.ne,
    measureReal_union hab hB.measurableSet hA.measure_lt_top.ne hB.measure_lt_top.ne] at bound
  have hpos : 0 ≤ 1-t := by linarith
  unfold A B at bound
  rw [scaleVolume μ _ _ hpos, scaleVolume μ _ _ hpos, ← mul_add] at bound
  have hv' := measureReal_union_le (μ := μ) L U
  rw [cover] at hv'
  have bern := one_add_mul_le_pow (show -2 ≤ -t by linarith) (finrank ℝ E)
  rw [← sub_eq_add_neg] at bern
  linarith [mul_le_mul_of_nonneg_right bern hn,
    mul_le_mul_of_nonneg_left hv' (pow_nonneg hpos (finrank ℝ E))]

/-- Volume bounds at the endpoints of either localization. -/
theorem volumeRatio {X Y : Set E} {x y : E} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hy : 0 < μ.real Y)
    (upper : X ⊆ Metric.closedBall x R) (lower : Metric.closedBall y r ⊆ Y)
    (hk : IsCompact Y) :
    μ.real X / μ.real Y ≤ (R/r)^finrank ℝ E := by
  have a := measureReal_mono (μ := μ) upper (isCompact_closedBall _ _).measure_lt_top.ne
  have b := measureReal_mono (μ := μ) lower hk.measure_lt_top.ne
  rw [μ.addHaar_real_closedBall _ hR] at a
  rw [μ.addHaar_real_closedBall _ hr.le] at b
  rw [div_pow, div_le_div_iff₀ hy (by positivity)]
  exact (mul_le_mul_of_nonneg_right a (by positivity)).trans (by
    rw [mul_assoc, mul_comm (μ.real _)]
    exact mul_le_mul_of_nonneg_left b (by positivity))
end Lemmata.LogarithmicLinearOracleComplexity
