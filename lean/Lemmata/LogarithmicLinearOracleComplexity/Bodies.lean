module
public import Lemmata.LogarithmicLinearOracleComplexity.Rates
public import Lemmata.LogarithmicLinearOracleComplexity.Existence
public import Lemmata.LogarithmicLinearOracleComplexity.Oracles
public import Mathlib.Analysis.Convex.Measure

@[expose] public section
noncomputable section
open Set MeasureTheory Module Real
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}

variable {X A : Set E} {z u : E} {δ D t : ℝ}

structure Solid (μ : Measure E) (X : Set E) : Prop where
  compact : IsCompact X
  convex : Convex ℝ X
  pos : 0 < μ.real X

structure Center (μ : Measure E) (p : Parameters) (X : Set E) (z : E) : Prop where
  mem : z ∈ X
  left : ∀ u : E, p.β*μ.real X ≤ μ.real (X ∩ {x | ⟪u,x⟫ ≤ ⟪u,z⟫})
  right : ∀ u : E, p.β*μ.real X ≤ μ.real (X ∩ {x | ⟪u,z⟫ ≤ ⟪u,x⟫})

def Centers (μ : Measure E) (p : Parameters) :=
  ∀ X, Solid μ X → ∃ z, Center μ p X z

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem positive (hk : IsCompact X) (hD : 0 < D) (h : Metric.closedBall z D ⊆ X) :
    0 < μ.real X := by
  apply ENNReal.toReal_pos _ hk.measure_lt_top.ne
  exact ne_of_gt ((Metric.isOpen_ball.measure_pos μ ⟨z,Metric.mem_ball_self hD⟩).trans_le
    (measure_mono (Metric.ball_subset_closedBall.trans h)))

theorem Solid.inside (h : Solid μ X) : (interior X).Nonempty := by
  by_contra! he
  have he' : X ⊆ frontier X := by rw [frontier,he,sdiff_empty]; exact subset_closure
  have hz := measure_mono_null he' (h.convex.addHaar_frontier μ)
  exact h.pos.ne' (by simp [measureReal_def,hz])

omit [MeasurableSpace E] [BorelSpace E] in
def cube (x : E) (D : ℝ) :=
  {y | ∀ i, |⟪stdOrthonormalBasis ℝ E i, y-x⟫| ≤ D}

omit [MeasurableSpace E] [BorelSpace E] in
theorem cubeUpper (hD : 0 ≤ D) :
    cube z D ⊆ Metric.closedBall z (D*√(finrank ℝ E)) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), ← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right]
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => D^2)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hy i) 2)).trans ?_
  simp [mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
theorem cubeLower : Metric.closedBall z D ⊆ cube z D := by
  intro y hy i
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  exact (abs_real_inner_le_norm _ _).trans (by rw [OrthonormalBasis.norm_eq_one,one_mul]; exact hy)

omit [MeasurableSpace E] [BorelSpace E] in
theorem cubeMargin {x y : E} (hx : x ∈ cube z D) (hy : ‖y-x‖ ≤ D) :
    y ∈ cube z (2*D) := by
  intro i
  have h := cubeLower (z := x) (D := D) (a := y) (by rwa [Metric.mem_closedBall,dist_eq_norm]) i
  rw [← sub_add_sub_cancel y x z, inner_add_right]
  exact (abs_add_le _ _).trans (by linarith [hx i])

omit [BorelSpace E] in
theorem cubeSolid (z : E) (hD : 0 < D) : Solid μ (cube z D) := by
  have hk : IsCompact (cube z D) := by
    refine (isCompact_closedBall _ _).of_isClosed_subset ?_ (cubeUpper hD.le)
    simp only [cube,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  refine ⟨hk, ?_, positive hk hD cubeLower⟩
  intro x hx y hy a b ha hb he i
  have hz : a • x + b • y - z = a • (x-z) + b • (y-z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  rw [hz,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  nlinarith [mul_le_mul_of_nonneg_left (hx i) ha, mul_le_mul_of_nonneg_left (hy i) hb]

omit [MeasurableSpace E] [BorelSpace E] in
theorem dirCompact (hd : 0 < δ) :
    IsCompact (directions (body X δ) A z t) := by
  refine (isCompact_closedBall (0:E) δ⁻¹).of_isClosed_subset ?_ ?_
  · unfold directions PolarBound
    rw [ofPred_and]
    simp only [ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  · intro q hq
    exact initialQ (A := ∅) (z := z) hd ⟨hq.1,by simp⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dirConvex {S : Set E} : Convex ℝ (directions S A z t) := by
  intro x hx y hy a b ha hb he
  constructor
  · intro v hv
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left (hx.1 v hv) ha,mul_le_mul_of_nonneg_left (hy.1 v hv) hb]
  · intro v hv
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact (show t = a*t+b*t by rw [← add_mul,he,one_mul]).le.trans (add_le_add (mul_le_mul_of_nonneg_left (hx.2 v hv) ha) (mul_le_mul_of_nonneg_left (hy.2 v hv) hb))

def spanWidth (X : Set E) (u : E) := sSup ((fun x => ⟪u,x⟫) '' X) - sInf ((fun x => ⟪u,x⟫) '' X)

theorem extrema (h : Solid μ X) (hu : u ≠ 0) :
    ∃ l ∈ X, ∃ r ∈ X, spanWidth X u = ⟪u,r⟫-⟪u,l⟫ ∧ 0 < spanWidth X u ∧
      ∀ x ∈ X, ∀ y ∈ X, ⟪u,x-y⟫ ≤ spanWidth X u := by
  obtain ⟨x,hx⟩ := h.inside
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let L := fun y => ⟪u,y⟫
  have hl : Continuous L := by unfold L; fun_prop
  have ne : X.Nonempty := ⟨x,interior_subset hx⟩
  obtain ⟨l,h₁,hmin⟩ := h.compact.exists_isMinOn ne hl.continuousOn
  obtain ⟨r,h₂,hmax⟩ := h.compact.exists_isMaxOn ne hl.continuousOn
  have eq : spanWidth X u = L r - L l := by
    have low : IsLeast (L '' X) (L l) := ⟨⟨_,h₁,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmin hy⟩
    have hi : IsGreatest (L '' X) (L r) := ⟨⟨_,h₂,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
    exact congrArg₂ (· - ·) hi.csSup_eq low.csInf_eq
  refine ⟨l,h₁,r,h₂,eq,?_,?_⟩
  · have hy : x + radial (a/2) u ∈ X := hs (by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
      exact (radial_norm (by positivity : 0 ≤ a/2) u).trans_lt (by linarith))
    have hb : L (x + radial (a/2) u) ≤ L r := hmax hy
    have hc : L l ≤ L x := hmin (interior_subset hx)
    rw [eq]
    unfold L at *
    rw [inner_add_right,real_inner_comm (radial _ _),radial_inner] at hb
    nlinarith [norm_pos_iff.mpr hu]
  · intro y hy v hv
    rw [inner_sub_right,eq]
    exact sub_le_sub (hmax hy) (hmin hv)

def retain (X : Set E) (z u : E) (t : ℝ) := {y ∈ X | ⟪u,y-z⟫ ≤ t}

theorem cut (hc : Solid μ X) (hz : Center μ p X z) (hu : u ≠ 0)
    (ht : 0 ≤ t) (ht' : t ≤ p.α * spanWidth X u) :
    Solid μ (retain X z u t) ∧
    ∀ y ∈ retain X z u t, Nonempty (Cut μ p X (retain X z u t) z y) := by
  obtain ⟨l,hl,r,hr,eq,hw,_⟩ := extrema hc hu
  let F := fun x => (⟪u,x⟫-⟪u,l⟫)/spanWidth X u
  have hF : Axis X F := by
    refine ⟨by unfold F; fun_prop, ?_,⟨l,hl,by simp [F]⟩,⟨r,hr,?_⟩⟩
    · intro a b c
      simp only [F,inner_add_right,real_inner_smul_right]
      ring
    · unfold F
      rw [← eq,div_self hw.ne']
  have same : retain X z u t = X ∩ {x | F x ≤ F z+t/spanWidth X u} := by
    ext x
    simp only [retain,mem_ofPred_eq,mem_inter_iff,F,inner_sub_right,← add_div,
      div_le_div_iff_of_pos_right hw]
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  have lhs : p.β*μ.real X ≤ μ.real (X ∩ {x | F x ≤ F z}) := by
    simpa only [F,div_le_div_iff_of_pos_right hw,sub_le_sub_iff_right] using hz.left u
  have rhs : p.β*μ.real X ≤ μ.real (X ∩ {x | F z ≤ F x}) := by
    simpa only [F,div_le_div_iff_of_pos_right hw,sub_le_sub_iff_right] using hz.right u
  refine ⟨⟨hc.compact.inter_right (isClosed_le (show Continuous (fun y => ⟪u,y-z⟫) by fun_prop) continuous_const),?_,?_⟩,
    fun y hy => ⟨⟨hc.convex,hc.compact,hc.pos,hz.mem,hy,F,hF,_,⟨div_nonneg ht hw.le,
      (div_le_iff₀ hw).mpr ht'⟩,same,lhs,rhs⟩⟩⟩
  · intro a ha b hb c d h₁ h₂ h₃
    refine ⟨hc.convex ha.1 hb.1 h₁ h₂ h₃,?_⟩
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have h₄ := ha.2
    have h₅ := hb.2
    rw [inner_sub_right] at h₄ h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ h₁,mul_le_mul_of_nonneg_left h₅ h₂,
      congrArg (fun s => s*⟪u,z⟫) h₃,congrArg (fun s => s*t) h₃]
  · rw [same]
    exact (mul_pos p.depth hc.pos).trans_le (lhs.trans (measureReal_mono
      (fun x hx => ⟨hx.1,le_add_of_le_of_nonneg hx.2 (div_nonneg ht hw.le)⟩)
      (hc.compact.inter_right (isClosed_le hF.cont continuous_const)).measure_lt_top.ne))
end Lemmata.LogarithmicLinearOracleComplexity.PDL
