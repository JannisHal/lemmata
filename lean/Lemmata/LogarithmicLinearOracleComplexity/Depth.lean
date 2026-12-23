module
public import Lemmata.LogarithmicLinearOracleComplexity.Volume

@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {X : Set E} {p : Parameters}

/-- An affine coordinate normalized at two extreme points. -/
structure Axis (X : Set E) (F : E → ℝ) : Prop where
  cont : Continuous F
  aff : ∀ (x y : E) (t : ℝ), F (t • x + (1-t) • y) = t*F x + (1-t)*F y
  lo : ∃ l ∈ X, F l = 0
  hi : ∃ u ∈ X, F u = 1

theorem shallowCut (hc : Convex ℝ X) (hk : IsCompact X)
    (hd : finrank ℝ E = p.d) {F : E → ℝ} (h : Axis X F)
    {a t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ p.α)
    (left : p.β*μ.real X ≤ μ.real (X ∩ {x | F x ≤ a}))
    (right : p.β*μ.real X ≤ μ.real (X ∩ {x | a ≤ F x})) :
    p.β*μ.real X ≤ μ.real (X ∩ {x | F x ≤ a+t}) ∧
    μ.real (X ∩ {x | F x ≤ a+t}) ≤ (1-p.β/2)*μ.real X := by
  let L := X ∩ {x | F x ≤ a+t}
  let U := X ∩ {x | a ≤ F x}
  have hl : IsCompact L := hk.inter_right (isClosed_le h.cont continuous_const)
  have hu : IsCompact U := hk.inter_right (isClosed_le continuous_const h.cont)
  refine ⟨left.trans (measureReal_mono (fun x hx =>
    ⟨hx.1, le_trans hx.2 (by linarith : a ≤ a+t)⟩) hl.measure_lt_top.ne), ?_⟩
  have eq : L ∩ U = X ∩ {x | a ≤ F x ∧ F x ≤ a+t} := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2.2,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩,h.1,h.2.1⟩⟩
  have sum := measureReal_union_add_inter (μ := μ) (s := L) hu.measurableSet
    hl.measure_lt_top.ne hu.measure_lt_top.ne
  rw [eq] at sum
  have le := measureReal_mono (μ := μ) (show L ∪ U ⊆ X from
    union_subset inter_subset_left inter_subset_left) hk.measure_lt_top.ne
  obtain ⟨l,hL,h₀⟩ := h.lo
  obtain ⟨u,hU,h₁⟩ := h.hi
  have hsl := slab μ hc hk (hd.symm ▸ p.dim) F h.cont h.aff hL hU h₀ h₁ a ht
  rw [hd] at hsl
  have hdim : (1:ℝ) ≤ p.d := by exact_mod_cast p.dim
  have hα := (le_div_iff₀ (by positivity)).mp ht'
  have sh : (p.d:ℝ)*t ≤ p.β/2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (p.d:ℝ) ≤ (p.d:ℝ)^2 by nlinarith) ht]
  change p.β*μ.real X ≤ μ.real U at right
  change μ.real L ≤ _
  linarith [mul_le_mul_of_nonneg_right sh (measureReal_nonneg (μ := μ) (s := X))]

theorem widthSurvives (hc : Convex ℝ X) (hk : IsCompact X)
    (hd : finrank ℝ E = p.d) {F : E → ℝ} (h : Axis X F)
    {Y : Set E} (hy : Y ⊆ X) (hp : 0 < μ.real X) (ret : p.β*μ.real X ≤ μ.real Y)
    {a θ : ℝ} (ht : 0 ≤ θ) (cover : ∀ y ∈ Y, a ≤ F y ∧ F y ≤ a+θ) :
    p.β / p.d ≤ θ := by
  obtain ⟨l,hL,h₀⟩ := h.lo
  obtain ⟨u,hU,h₁⟩ := h.hi
  have hsl := slab μ hc hk (hd.symm ▸ p.dim) F h.cont h.aff hL hU h₀ h₁ a ht
  rw [hd] at hsl
  have hs : IsCompact (X ∩ {x | a ≤ F x ∧ F x ≤ a+θ}) := hk.inter_right
    ((isClosed_le continuous_const h.cont).inter (isClosed_le h.cont continuous_const))
  have b := ret.trans ((measureReal_mono (s₂ := X ∩ {x | a ≤ F x ∧ F x ≤ a+θ}) (fun x hx => ⟨hy hx,cover x hx⟩)
    hs.measure_lt_top.ne).trans hsl)
  rw [div_le_iff₀ (by exact_mod_cast p.dim : (0:ℝ) < p.d), mul_comm]
  exact le_of_mul_le_mul_right b hp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A failed test cuts off a closed halfspace through the queried center. -/
theorem failedCut {P P' : Set E} (hk : IsCompact P) (hk' : IsCompact P') (hsub : P' ⊆ P)
    {F : E → ℝ} (hf : Continuous F) {z : E}
    (depth : p.β*μ.real P ≤ μ.real (P ∩ {q | F q ≤ F z}))
    (excl : ∀ q ∈ P', F z < F q) : μ.real P' ≤ (1-p.β)*μ.real P := by
  have hc := hk.inter_right (isClosed_le hf (continuous_const (y := F z)))
  have hdis : Disjoint P' (P ∩ {q | F q ≤ F z}) :=
    disjoint_left.mpr fun q hq h => (excl q hq).not_ge h.2
  have b := measureReal_mono (μ := μ) (union_subset hsub
    (show P ∩ {q | F q ≤ F z} ⊆ P from inter_subset_left)) hk.measure_lt_top.ne
  rw [measureReal_union hdis hc.measurableSet hk'.measure_lt_top.ne hc.measure_lt_top.ne] at b
  linarith
end Lemmata.LogarithmicLinearOracleComplexity
