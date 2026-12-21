module

public import Lemmata.RiemannianGD.Proof.Danskin
public import Lemmata.RiemannianGD.Proof.SphereArc

@[expose] public section

/-!
# Lemma 10 fails without a unique proximal point

In a cap of the sphere, of radius less than `π/2`, the point `y` on the far side of a short
arc has the two endpoints of the arc as its projections, and half the squared distance to the
arc, the Moreau envelope of the indicator, has no gradient at `y`. In the same caps the
logarithm is continuous, so the corrected Lemma 10 applies whenever the proximal point is
unique.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian Lemmata.ConstantCurvature Real Filter Topology
open scoped RealInnerProductSpace

section Touch

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **A first-order vector is determined by a function touching from above.** If `m` has the
first-order expansion at `y` with the vector `g`, `m(z) - m(y) ≤ ⟪u, log_y z⟫ + K d(y, z)²` for
all `z`, and every tangent direction at `y` is the logarithm of points `z` at small distances,
then `g = u`. -/
theorem firstOrder_eq_of_touch {m : M → ℝ} {y : M} {g u : T y} {K : ℝ}
    (hg : Tendsto (fun z => (m z - m y - ⟪g, logMap y z⟫) / dist y z) (𝓝 y) (𝓝 0))
    (hup : ∀ z, m z - m y ≤ ⟪u, logMap y z⟫ + K * dist y z ^ 2)
    (hdir : ∀ v : T y, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ z, logMap y z = t • v) : g = u := by
  by_contra hne
  set w := g - u with hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hδR⟩ := Metric.tendsto_nhds_nhds.mp hg (‖w‖ / 2) (by positivity)
  have hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), K * t < 1 / 2 := by
    have : Tendsto (fun t : ℝ => K * t) (𝓝[>] 0) (𝓝 (K * 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id).tendsto 0)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖w‖ < δ := by
    have : Tendsto (fun t : ℝ => t * ‖w‖) (𝓝[>] 0) (𝓝 (0 * ‖w‖)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.mul continuous_const).tendsto 0)
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hδ)
  obtain ⟨t, ⟨z, hz⟩, hKt, hts, ht⟩ :=
    ((hdir w).and (hK.and (hsmall.and self_mem_nhdsWithin))).exists
  change 0 < t at ht
  have hd : dist y z = t * ‖w‖ := by
    rw [← norm_logMap, hz, norm_smul, Real.norm_of_nonneg ht.le]
  have hlt : dist z y < δ := by rw [dist_comm, hd]; exact hts
  have h1 := hδR hlt
  rw [Real.dist_eq, sub_zero, hd, abs_lt] at h1
  have h2 := hup z
  rw [hz, hd, real_inner_smul_right] at h2
  have hinner : ⟪u, w⟫ = ⟪g, w⟫ - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 = ⟪g, w⟫ - ⟪u, w⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left, ← hw]
    linarith
  rw [hz, real_inner_smul_right] at h1
  have hpos : 0 < t * ‖w‖ := by positivity
  rw [lt_div_iff₀ hpos] at h1
  rw [hinner] at h2
  nlinarith [h1.1, mul_pos ht hw0]

end Touch

section SphereLemma10

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e₁ e₂ e₃ : V}
  (h : Frame3 e₁ e₂ e₃)

include h in
theorem inner_lift_zero (s s' : ℝ) :
    ⟪liftVec e₁ e₂ e₃ 0 s, liftVec e₁ e₂ e₃ 0 s'⟫ = cos (s - s') := by
  have h0 := inner_arc_arc h 0 0
  have h3 := h.2.2.1
  have e : ⟪arcVec e₁ e₂ 0, e₃⟫ = 0 := by rw [real_inner_comm]; exact inner_e3_arc h 0
  simp only [liftVec, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h0, e, inner_e3_arc h, h3, sub_self, cos_zero, cos_sub]
  ring

/-- The radius of the cap of the example. -/
noncomputable def capRadius : ℝ := π / 2 - 1 / 4

theorem capRadius_lt : capRadius < π / 2 := by unfold capRadius; linarith

/-- The cap of radius `π/2 - 1/4` around `cos(π/3) e₁ + sin(π/3) e₃`. -/
abbrev ExCap (h : Frame3 e₁ e₂ e₃) := Sphere.Cap (liftPt h 0 (π / 3)) capRadius capRadius_lt

theorem cos_capRadius_le : cos capRadius ≤ 1 / 4 := by
  unfold capRadius
  rw [cos_pi_div_two_sub]
  exact (sin_le (by norm_num)).trans (le_refl _)

include h in
theorem arc_mem_ex {θ : ℝ} (hθ : θ ∈ Set.Icc (-(π / 4)) (π / 4)) :
    dist (arcPt h θ) (liftPt h 0 (π / 3)) ≤ capRadius := by
  apply Sphere.dist_le_of_cos (by unfold capRadius; linarith [two_le_pi])
    (by unfold capRadius; linarith [pi_pos])
  change cos capRadius ≤ ⟪arcVec e₁ e₂ θ, liftVec e₁ e₂ e₃ 0 (π / 3)⟫
  rw [real_inner_comm, inner_lift_arc h, cos_pi_div_three, zero_sub, cos_neg]
  have hc : cos (π / 4) ≤ cos θ := by
    rw [← cos_abs θ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos])
      (by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2])
  rw [cos_pi_div_four] at hc
  have hs : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by rw [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith [cos_capRadius_le]

theorem dist_far (h : Frame3 e₁ e₂ e₃) :
    dist (liftPt h 0 (2 * π / 3)) (liftPt h 0 (π / 3)) = π / 3 := by
  apply Sphere.dist_of_cos (by positivity) (by linarith [pi_pos])
  change ⟪liftVec e₁ e₂ e₃ 0 (2 * π / 3), liftVec e₁ e₂ e₃ 0 (π / 3)⟫ = cos (π / 3)
  rw [inner_lift_zero h]
  ring_nf

theorem third_lt_capRadius : π / 3 < capRadius := by
  unfold capRadius; linarith [two_le_pi]

/-- A point of the arc in the cap of the example. -/
noncomputable def exArc {θ : ℝ} (hθ : θ ∈ Set.Icc (-(π / 4)) (π / 4)) : ExCap h :=
  ⟨arcPt h θ, arc_mem_ex h hθ⟩

/-- The far point `cos(2π/3) e₁ + sin(2π/3) e₃`. -/
noncomputable def exFar : ExCap h :=
  ⟨liftPt h 0 (2 * π / 3), (dist_far h).le.trans third_lt_capRadius.le⟩

/-- The arc `{cos θ e₁ + sin θ e₂ : |θ| ≤ π/4}` in the cap of the example. -/
def exArcSet : Set (ExCap h) :=
  {p | ∃ θ ∈ Set.Icc (-(π / 4)) (π / 4), p.point = arcPt h θ}

theorem exArcSet_gConvex : GConvexSet (exArcSet h) := by
  rintro p ⟨θ₁, hθ₁, hp⟩ q ⟨θ₂, hθ₂, hq⟩ t ht
  have hab : |θ₁ - θ₂| ≤ π := by
    rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, pi_pos]
  have hdist : dist p q = |θ₁ - θ₂| := by
    rw [Sphere.Cap.dist_eq, hp, hq, dist_arc h hab]
  refine ⟨θ₁ + t * (θ₂ - θ₁), ⟨?_, ?_⟩, ?_⟩
  · nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, ht.1, ht.2]
  · nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, ht.1, ht.2]
  rcases eq_or_ne θ₁ θ₂ with he | hne
  · have hpq : p = q := Sphere.Cap.ext (by rw [hp, hq, he])
    rw [hpq, geodesic_self q ht, hq, ← he, sub_self, mul_zero, add_zero]
  have hd : 0 < dist p q := by
    rw [hdist]; exact abs_pos.mpr (sub_ne_zero.mpr hne)
  apply Sphere.ext
  rw [Sphere.Cap.geodesic_vec p q hd ht, hdist, hp, hq]
  change (sin ((1 - t) * |θ₁ - θ₂|) / sin |θ₁ - θ₂|) • arcVec e₁ e₂ θ₁ +
      (sin (t * |θ₁ - θ₂|) / sin |θ₁ - θ₂|) • arcVec e₁ e₂ θ₂ = arcVec e₁ e₂ (θ₁ + t * (θ₂ - θ₁))
  set δ := θ₂ - θ₁ with hδ
  have hθ₂' : θ₂ = θ₁ + δ := by rw [hδ]; ring
  have habs : |θ₁ - θ₂| = |δ| := by rw [hδ, abs_sub_comm]
  have hsδ : sin δ ≠ 0 := by
    have h0 : 0 < |δ| := by rw [← habs]; rw [hdist] at hd; exact hd
    have h1 : |δ| < π := by
      rw [← habs, abs_lt]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, pi_pos]
    have := sin_pos_of_pos_of_lt_pi h0 h1
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · rw [abs_of_nonneg hδ0] at this; exact this.ne'
    · rw [abs_of_neg hδ0, sin_neg] at this; linarith
  have hc1 : sin ((1 - t) * |δ|) / sin |δ| = sin ((1 - t) * δ) / sin δ := by
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · rw [abs_of_nonneg hδ0]
    · rw [abs_of_neg hδ0, mul_neg, sin_neg, sin_neg, neg_div_neg_eq]
  have hc2 : sin (t * |δ|) / sin |δ| = sin (t * δ) / sin δ := by
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · rw [abs_of_nonneg hδ0]
    · rw [abs_of_neg hδ0, mul_neg, sin_neg, sin_neg, neg_div_neg_eq]
  rw [habs, hc1, hc2, hθ₂']
  exact slerp_arc θ₁ δ t hsδ

theorem exArcSet_compact : IsCompact (exArcSet h) := by
  classical
  have hab : -(π / 4) ≤ π / 4 := by linarith [pi_pos]
  let F : ℝ → ExCap h := fun θ => exArc h (Set.projIcc (-(π / 4)) (π / 4) hab θ).2
  have hF : ∀ θ (hθ : θ ∈ Set.Icc (-(π / 4)) (π / 4)), F θ = exArc h hθ := fun θ hθ => by
    simp only [F, Set.projIcc_of_mem hab hθ]
  have hlip : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro θ φ
    rw [NNReal.coe_one, one_mul, Sphere.Cap.dist_eq]
    set a := Set.projIcc (-(π / 4)) (π / 4) hab θ
    set b := Set.projIcc (-(π / 4)) (π / 4) hab φ
    have hab' : |(a : ℝ) - b| ≤ π := by
      rw [abs_le]; constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2, pi_pos]
    change dist (arcPt h (a : ℝ)) (arcPt h (b : ℝ)) ≤ dist θ φ
    rw [dist_arc h hab']
    have := (LipschitzWith.projIcc hab).dist_le_mul θ φ
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at this
    exact this
  have himg : exArcSet h = F '' Set.Icc (-(π / 4)) (π / 4) := by
    ext p
    constructor
    · rintro ⟨θ, hθ, hp⟩
      exact ⟨θ, hθ, by rw [hF θ hθ]; exact Sphere.Cap.ext hp.symm⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨θ, hθ, by rw [hF θ hθ]; rfl⟩
  rw [himg]
  exact isCompact_Icc.image hlip.continuous

theorem quarter_mem : π / 4 ∈ Set.Icc (-(π / 4)) (π / 4) := ⟨by linarith [pi_pos], le_rfl⟩

theorem neg_quarter_mem : -(π / 4) ∈ Set.Icc (-(π / 4)) (π / 4) := ⟨le_rfl, by linarith [pi_pos]⟩

/-- Both endpoints of the arc are proximal points of the far point, for `f = 0` and `η = 1`. -/
theorem far_prox {θ : ℝ} (hθ : θ = π / 4 ∨ θ = -(π / 4)) (hm : θ ∈ Set.Icc (-(π / 4)) (π / 4)) :
    IsProximalPoint (exArcSet h) (fun _ => 0) 1 (exFar h) (exArc h hm) := by
  refine ⟨⟨θ, hm, rfl⟩, fun z ⟨φ, hφ, hz⟩ => ?_⟩
  have hcos : cos θ = cos (π / 4) := by
    rcases hθ with rfl | rfl
    · rfl
    · rw [cos_neg]
  have key : dist (exArc h hm) (exFar h) ≤ dist z (exFar h) := by
    rw [Sphere.Cap.dist_eq, Sphere.Cap.dist_eq]
    apply Sphere.dist_le_of_cos dist_nonneg (Sphere.dist_le_pi _ _)
    rw [Sphere.cos_dist, hz]
    change ⟪arcVec e₁ e₂ φ, liftVec e₁ e₂ e₃ 0 (2 * π / 3)⟫ ≤
      ⟪arcVec e₁ e₂ θ, liftVec e₁ e₂ e₃ 0 (2 * π / 3)⟫
    rw [real_inner_comm (liftVec e₁ e₂ e₃ 0 (2 * π / 3)) (arcVec e₁ e₂ φ),
      real_inner_comm (liftVec e₁ e₂ e₃ 0 (2 * π / 3)) (arcVec e₁ e₂ θ), inner_lift_arc h,
      inner_lift_arc h, zero_sub, zero_sub, cos_neg, cos_neg, hcos]
    have hc2 : cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    have hφc : cos (π / 4) ≤ cos φ := by
      rw [← cos_abs φ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [pi_pos])
        (by rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2])
    rw [hc2]
    linarith
  have := pow_le_pow_left₀ dist_nonneg key 2
  linarith

theorem ends_ne :
    exArc h quarter_mem ≠ exArc h neg_quarter_mem := by
  intro he
  have hd := congrArg (fun p : ExCap h => dist p.point (arcPt h (-(π / 4)))) he
  simp only [exArc, dist_self] at hd
  have hab : |π / 4 - -(π / 4)| ≤ π := by
    rw [abs_le]; constructor <;> linarith [pi_pos]
  rw [dist_arc h hab] at hd
  have : 0 < |π / 4 - -(π / 4)| := abs_pos.mpr (by linarith [pi_pos])
  linarith

/-- Every tangent direction at the far point is the logarithm of points of the cap at small
distances. -/
theorem far_directions (v : Sphere.tangent (exFar h).point) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ z : ExCap h, logMap (exFar h) z = t • v := by
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖v‖ < capRadius - π / 3 := by
    have : Tendsto (fun t : ℝ => t * ‖v‖) (𝓝[>] 0) (𝓝 (0 * ‖v‖)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.mul continuous_const).tendsto 0)
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by linarith [third_lt_capRadius]))
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have hn : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
  have hπ : ‖t • v‖ < π := by
    rw [hn]; unfold capRadius at ht; linarith [pi_pos]
  have hmem : dist (Sphere.expPt (exFar h).point (t • v)) (liftPt h 0 (π / 3)) ≤ capRadius := by
    calc dist (Sphere.expPt (exFar h).point (t • v)) (liftPt h 0 (π / 3))
        ≤ dist (Sphere.expPt (exFar h).point (t • v)) (exFar h).point +
            dist (exFar h).point (liftPt h 0 (π / 3)) := dist_triangle _ _ _
      _ = ‖t • v‖ + π / 3 := by
          rw [dist_comm, Sphere.dist_expPt _ _ hπ.le]
          congr 1
          exact dist_far h
      _ ≤ capRadius := by rw [hn]; linarith
  exact ⟨⟨_, hmem⟩, Sphere.logVec_expPt _ _ hπ⟩

/-- The envelope is at most half the squared distance to a point of the arc, and touches it at
the far point. -/
theorem envelope_touch {θ : ℝ} (hθ : θ = π / 4 ∨ θ = -(π / 4))
    (hm : θ ∈ Set.Icc (-(π / 4)) (π / 4)) (z : ExCap h) :
    moreauEnvelope (exArcSet h) (fun _ => 0) 1 z -
        moreauEnvelope (exArcSet h) (fun _ => 0) 1 (exFar h) ≤
      ⟪-logMap (exFar h) (exArc h hm), logMap (exFar h) z⟫ +
        zeta 1 (dist (exFar h) (exArc h hm)) / 2 * dist (exFar h) z ^ 2 := by
  have hle : moreauEnvelope (exArcSet h) (fun _ => 0) 1 z ≤
      0 + dist (exArc h hm) z ^ 2 / (2 * 1) := by
    have hb : BddBelow (Set.range fun w : exArcSet h =>
        (fun _ => (0 : ℝ)) (w : ExCap h) + dist (w : ExCap h) z ^ 2 / (2 * 1)) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩
    exact ciInf_le hb ⟨exArc h hm, θ, hm, rfl⟩
  have heq := moreauEnvelope_eq (far_prox h hθ hm)
  have hcos := (Sphere.Cap.upper (liftPt h 0 (π / 3)) capRadius_lt) (exFar h) z (exArc h hm)
  have hc := real_inner_comm (logMap (exFar h) z) (logMap (exFar h) (exArc h hm))
  rw [heq, inner_neg_left]
  rw [dist_comm (exArc h hm) z] at hle
  rw [dist_comm (exArc h hm) (exFar h)]
  linarith [hcos]

/-- **Lemma 10 fails without a unique proximal point.** In a cap of the sphere of radius less
than `π/2`, the arc `X = {cos θ e₁ + sin θ e₂ : |θ| ≤ π/4}` is geodesically convex and compact,
the far point `y = cos(2π/3) e₁ + sin(2π/3) e₃` has the two endpoints of the arc as proximal
points for `f = 0` and `η = 1`, and the Moreau envelope `M = d(·, X)²/2` has no first-order
expansion at `y`. -/
theorem moreau_gradient_fails_aux :
    GConvexSet (exArcSet h) ∧ IsCompact (exArcSet h) ∧
      IsProximalPoint (exArcSet h) (fun _ => 0) 1 (exFar h) (exArc h quarter_mem) ∧
      IsProximalPoint (exArcSet h) (fun _ => 0) 1 (exFar h) (exArc h neg_quarter_mem) ∧
      exArc h quarter_mem ≠ exArc h neg_quarter_mem ∧
      ¬∃ g : Sphere.tangent (exFar h).point,
        Tendsto (fun z => (moreauEnvelope (exArcSet h) (fun _ => 0) 1 z -
          moreauEnvelope (exArcSet h) (fun _ => 0) 1 (exFar h) - ⟪g, logMap (exFar h) z⟫) /
            dist (exFar h) z) (𝓝 (exFar h)) (𝓝 0) := by
  refine ⟨exArcSet_gConvex h, exArcSet_compact h, far_prox h (Or.inl rfl) quarter_mem,
    far_prox h (Or.inr rfl) neg_quarter_mem, ends_ne h, ?_⟩
  rintro ⟨g, hg⟩
  have h1 := firstOrder_eq_of_touch (m := moreauEnvelope (exArcSet h) (fun _ => 0) 1)
    (y := exFar h) (g := g) (u := -logMap (exFar h) (exArc h quarter_mem))
    (K := zeta 1 (dist (exFar h) (exArc h quarter_mem)) / 2) hg
    (envelope_touch h (Or.inl rfl) quarter_mem) (far_directions h)
  have h2 := firstOrder_eq_of_touch (m := moreauEnvelope (exArcSet h) (fun _ => 0) 1)
    (y := exFar h) (g := g) (u := -logMap (exFar h) (exArc h neg_quarter_mem))
    (K := zeta 1 (dist (exFar h) (exArc h neg_quarter_mem)) / 2) hg
    (envelope_touch h (Or.inr rfl) neg_quarter_mem) (far_directions h)
  have h3 : logMap (exFar h) (exArc h quarter_mem) = logMap (exFar h) (exArc h neg_quarter_mem) :=
    neg_injective (h1.symm.trans h2)
  exact ends_ne h (logMap_injective _ h3)

end SphereLemma10

/-- The example of `moreau_gradient_fails_aux` for three orthonormal vectors, packaged. -/
theorem moreau_gradient_fails_pkg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e₁ e₂ e₃ : V) (h1 : ⟪e₁, e₁⟫ = 1) (h2 : ⟪e₂, e₂⟫ = 1) (h3 : ⟪e₃, e₃⟫ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) :
    ∃ (c : Sphere V) (R : ℝ) (hR : R < π / 2) (X : Set (c.Cap R hR)) (y p q : c.Cap R hR),
      GConvexSet X ∧ IsCompact X ∧ IsProximalPoint X (fun _ => 0) 1 y p ∧
        IsProximalPoint X (fun _ => 0) 1 y q ∧ p ≠ q ∧
        ¬∃ g : Sphere.tangent y.point,
          Tendsto (fun z => (moreauEnvelope X (fun _ => 0) 1 z - moreauEnvelope X (fun _ => 0) 1 y -
            ⟪g, logMap y z⟫) / dist y z) (𝓝 y) (𝓝 0) := by
  have h : Frame3 e₁ e₂ e₃ := ⟨h1, h2, h3, h12, h13, h23⟩
  exact ⟨_, _, capRadius_lt, exArcSet h, exFar h, exArc h quarter_mem, exArc h neg_quarter_mem,
    moreau_gradient_fails_aux h⟩

section CapLemma10

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The chord is at most the angle: `‖x - y‖ ≤ d(x, y)` on the unit sphere. -/
theorem chord_le_dist (x y : Sphere V) : ‖x.vec - y.vec‖ ≤ dist x y := by
  have h1 : ‖x.vec - y.vec‖ ^ 2 = 2 - 2 * cos (dist x y) := by
    rw [norm_sub_sq_real, x.unit, y.unit, Sphere.cos_dist]
    ring
  have h2 := Real.one_sub_sq_div_two_le_cos (x := dist x y)
  have h3 : ‖x.vec - y.vec‖ ^ 2 ≤ dist x y ^ 2 := by rw [h1]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) dist_nonneg two_ne_zero).mp h3

/-- **The logarithm of a cap is continuous** in its second argument. -/
theorem cap_continuous_logMap {c : Sphere V} {R : ℝ} {hR : R < π / 2}
    (x : Sphere.Cap c R hR) : Continuous fun y : Sphere.Cap c R hR => logMap x y := by
  have hvec : Continuous fun y : Sphere.Cap c R hR => y.point.vec := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Sphere.Cap.dist_eq]
    exact chord_le_dist _ _
  have hd : Continuous fun y : Sphere.Cap c R hR => dist x.point y.point := by
    have : Continuous fun y : Sphere.Cap c R hR => dist x y := continuous_const.dist continuous_id
    exact this
  have hs : ∀ y : Sphere.Cap c R hR, sinc (dist x.point y.point) ≠ 0 := fun y =>
    (Sphere.sinc_pos dist_nonneg (Sphere.Cap.short x y)).ne'
  change Continuous fun y : Sphere.Cap c R hR => Sphere.logVec x.point y.point
  unfold Sphere.logVec
  apply Continuous.subtype_mk
  exact ((Real.continuous_sinc.comp hd).inv₀ hs).smul
    (hvec.sub ((Real.continuous_cos.comp hd).smul continuous_const))

/-- **Lemma 10 on caps.** In a cap of the sphere of radius less than `π/2`, for a compact set `X`,
a lower semicontinuous `f` and `η > 0`, if `x` has a unique proximal point `p`, the Moreau
envelope has the first-order expansion at `x` with the vector `-η⁻¹ log_x p`. -/
theorem moreau_gradient_cap_aux {c : Sphere V} {R : ℝ} {hR : R < π / 2}
    {X : Set (Sphere.Cap c R hR)} (hX : IsCompact X) {f : Sphere.Cap c R hR → ℝ}
    (hl : LowerSemicontinuousOn f X) {η : ℝ} (hη : 0 < η) {x p : Sphere.Cap c R hR}
    (hp : IsProximalPoint X f η x p) (huniq : ∀ q, IsProximalPoint X f η x q → q = p) :
    Tendsto (fun y => (moreauEnvelope X f η y - moreauEnvelope X f η x -
      ⟪-(η⁻¹ • logMap x p), logMap x y⟫) / dist x y) (𝓝 x) (𝓝 0) := by
  have hR0 : 0 ≤ R := dist_nonneg.trans x.mem
  apply moreau_gradient_curved_aux (Sphere.Cap.upper c hR) (Sphere.Cap.lower c hR) hX hl hη hp huniq
    (D := 2 * R) (r := (π - 2 * R) / 2)
  · intro a _
    rw [Sphere.Cap.dist_eq]
    calc dist a.point x.point ≤ dist a.point c + dist c x.point := dist_triangle _ _ _
      _ ≤ R + R := add_le_add a.mem (by rw [dist_comm]; exact x.mem)
      _ = 2 * R := by ring
  · linarith
  · intro _
    rw [Real.sqrt_one, mul_one]
    linarith
  · exact (cap_continuous_logMap x).continuousWithinAt

end CapLemma10

end Lemmata.RiemannianGD
