module

public import Lemmata.RLModelMismatch.Proof.ProjectedField
public import Lemmata.RLModelMismatch.Proof.Directions
public import Lemmata.RLModelMismatch.Proof.Independent
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

export Lemmata.RL (TwoScales power_steps)

namespace ProjectedFlow

def clip (l u x : ℝ) := max l (min x u)

lemma clip_eq {l u x : ℝ} (h : x ∈ Set.Icc l u) : clip l u x = x :=
  (congrArg (max l) (min_eq_left h.2)).trans (max_eq_right h.1)

lemma clip_nearest {l u : ℝ} (h : l ≤ u) : NearestMap (Set.Icc l u) (clip l u) := by
  intro x
  refine ⟨⟨le_max_left .., max_le h (min_le_right ..)⟩, fun y hy => ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total x l with h₁ | h₁
  · rw [clip, max_eq_left ((min_le_left ..).trans h₁), abs_of_nonpos (sub_nonpos.mpr h₁),
      abs_of_nonpos (sub_nonpos.mpr (h₁.trans hy.1))]
    linarith [hy.1]
  rcases le_total x u with h₂ | h₂
  · rw [clip_eq ⟨h₁,h₂⟩, sub_self, abs_zero]; exact abs_nonneg _
  · rw [clip, min_eq_right h₂, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h₂),
      abs_of_nonneg (sub_nonneg.mpr (hy.2.trans h₂))]
    linarith [hy.2]

/-- At the upper endpoint of [0,1] the two-sided limit for the constant
outward field does not exist. The inward right velocity is not tangent to the boundary. -/
theorem boundary_velocity : (
    let Γ := clip 0 1
    NearestMap (Set.Icc 0 1) Γ ∧
    Tendsto (projectedQuotient Γ 1 1) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (projectedQuotient Γ 1 1) (𝓝[<] 0) (𝓝 1) ∧
    (¬ ∃ l, Tendsto (projectedQuotient Γ 1 1) (𝓝[≠] 0) (𝓝 l)) ∧
    Tendsto (projectedQuotient Γ 1 (-1)) (𝓝[>] 0) (𝓝 (-1))) := by
  have hr : Tendsto (projectedQuotient (clip 0 1) 1 1) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp [projectedQuotient, clip, min_eq_right (by linarith : 1 ≤ 1 + h)]
  have hl : Tendsto (projectedQuotient (clip 0 1) 1 1) (𝓝[<] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with h (hh : h < 0) hh'
    simp only [projectedQuotient, smul_eq_mul, mul_one,
      clip_eq (show 1 + h ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith, by linarith⟩), add_sub_cancel_left,
      inv_mul_cancel₀ hh.ne]
  refine ⟨clip_nearest zero_le_one,hr,hl,?_,?_⟩
  · rintro ⟨l,h⟩
    have he := tendsto_nhds_unique hr (h.mono_left (nhdsGT_le_nhdsNE 0))
    have he' := tendsto_nhds_unique hl (h.mono_left (nhdsLT_le_nhdsNE 0))
    linarith
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with h (hh : 0 < h) hh'
    rw [projectedQuotient, smul_eq_mul, smul_eq_mul, clip_eq (show 1 + h * -1 ∈ Set.Icc (0:ℝ) 1 from
      ⟨by linarith, by linarith⟩), add_sub_cancel_left, inv_mul_cancel_left₀ hh.ne']

/-- The right derivative need not define a continuous field on the constraint
set, even when the original field is constant. -/
theorem velocity_jump (g : ℝ → ℝ)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (projectedQuotient (clip 0 1) t 1) (𝓝[>] 0) (𝓝 (g t))) :
    g 1 = 0 ∧ (∀ t ∈ Set.Ioo (0:ℝ) 1, g t = 1) ∧ ¬ ContinuousWithinAt g (Set.Icc 0 1) 1 := by
  have he := tendsto_nhds_unique (hg 1 ⟨zero_le_one,le_rfl⟩) boundary_velocity.2.1
  have hi (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : g t = 1 := by
    apply tendsto_nhds_unique (hg t ⟨ht.1.le,ht.2.le⟩)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr ht.2))] with h (hh : 0 < h) hh'
    simp only [projectedQuotient, smul_eq_mul, mul_one,
      clip_eq (show t + h ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [ht.1], by linarith⟩),
      add_sub_cancel_left, inv_mul_cancel₀ hh.ne']
  refine ⟨he,hi,fun hc => ?_⟩
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht' using ⟨ht',ht⟩
  have ht : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := hc.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (hlt.mono fun _ h => ⟨h.1.le,h.2.le⟩)))
  have hu : Tendsto g (𝓝[<] 1) (𝓝 1) := tendsto_const_nhds.congr' (hlt.mono fun _ h => (hi _ h).symm)
  exact zero_ne_one (he.symm.trans (tendsto_nhds_unique ht hu))

/-- Zero one-sided projected velocity for the negative half-gradient. Every
stable equilibrium must at least satisfy this, independently of stability convention. -/
def Equilibrium (l u : ℝ) (J : ℝ → ℝ) (t : ℝ) : Prop :=
  t ∈ Set.Icc l u ∧ ∃ d, HasDerivAt J d t ∧
    Tendsto (projectedQuotient (clip l u) t (-d/2)) (𝓝[>] 0) (𝓝 0)

lemma interior_zero {l u x : ℝ} {J : ℝ → ℝ} (hx : x ∈ Set.Ioo l u) (he : Equilibrium l u J x) :
    deriv J x = 0 := by
  obtain ⟨hx',d,hd,h⟩ := he
  have hf := (projected_stationary (convex_Icc l u) (clip_nearest (hx'.1.trans hx'.2)) hx' _).mp h
  have ha := hf l (Set.left_mem_Icc.mpr (hx'.1.trans hx'.2))
  have hb := hf u (Set.right_mem_Icc.mpr (hx'.1.trans hx'.2))
  change (l-x) * (-d/2) ≤ 0 at ha
  change (u-x) * (-d/2) ≤ 0 at hb
  rw [hd.deriv]
  rcases lt_trichotomy d 0 with hlt | heq | hgt
  · exact (hb.not_gt (mul_pos (sub_pos.mpr hx.2) (by linarith))).elim
  · exact heq
  · exact (ha.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hx.1) (by linarith))).elim

/-- A nonzero continuous derivative at an interior point excludes a whole
neighborhood from the equilibrium set, not just the point itself. -/
theorem equilibrium_gap {l u x : ℝ} {J : ℝ → ℝ} (hx : x ∈ Set.Ioo l u)
    (hc : ContinuousAt (deriv J) x) (hd : deriv J x ≠ 0) :
    ∃ ε > 0, ∀ t, Equilibrium l u J t → ε ≤ |t - x| := by
  have h : ∀ᶠ t in 𝓝 x, ¬ Equilibrium l u J t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2, hc.eventually_ne hd] with t ht ht' he
    exact ht' (interior_zero ht he)
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨ε,hε,fun _ he => le_of_not_gt fun h' => hb (by rw [Real.dist_eq]; exact h') he⟩

end ProjectedFlow

namespace NonlinearExample
open ProjectedFlow (clip Equilibrium equilibrium_gap)

/-- The example has a globally Lipschitz feature column in Euclidean norm,
smooth values and a uniformly positive Gram scalar. -/
theorem gtd_regular :
    (∀ t, HasDerivAt v₁ (2*t) t ∧ HasDerivAt v₂ 1 t ∧ 1/2 ≤ gram t) ∧
    ∀ t s : ℝ, Real.sqrt ((2*t-2*s)^2 + (1-1)^2) = 2 * |t-s| := by
  refine ⟨fun t => ⟨?_,(hasDerivAt_id' t).const_add 1,?_⟩, fun t s => ?_⟩
  · have h := ((hasDerivAt_id' t).pow 2).const_add 1
    change HasDerivAt v₁ _ t at h
    norm_num at h; exact h
  · unfold gram; nlinarith [sq_nonneg (2*t)]
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,← mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]

def gtdRun (a b : ℕ → ℝ) (X : ℕ → Bool × Bool) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n+1 =>
    let s := gtdRun a b X n
    let r := step (a n) (b n) s.1 s.2 (X n).1 (X n).2
    (clip (-2) 2 r.1,r.2)

/-- With the literal loss (119), even the projected iterates stay uniformly away
from every equilibrium on every sample path. -/
theorem gtd_failure (a b : ℕ → ℝ) :
    ContDiff ℝ 1 shownLoss ∧ (∀ t, 0 < gram t) ∧
    ∃ ε > 0, ∀ X n, gtdRun a b X n = (0,0) ∧
      ∀ t, Equilibrium (-2) 2 shownLoss t → ε ≤ |t - (gtdRun a b X n).1| := by
  have hc : ContDiff ℝ 1 shownLoss := by
    unfold shownLoss coeff nextTerm v₁ v₂
    fun_prop (disch := intros; positivity)
  obtain ⟨ε,hε,he⟩ := equilibrium_gap (show (0:ℝ) ∈ Set.Ioo (-2) 2 from ⟨by norm_num, by norm_num⟩)
    hc.continuous_deriv_one.continuousAt (by rw [frozen.1.deriv]; norm_num)
  refine ⟨hc,losses.1,ε,hε,fun X n => ?_⟩
  have hr : gtdRun a b X n = (0,0) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [gtdRun, ih, frozen.2]; norm_num [clip]
  rw [hr]; exact ⟨rfl,he⟩

end NonlinearExample
end
end Lemmata.RLModelMismatch
