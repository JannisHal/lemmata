module

public import Lemmata.ConstantCurvature.Main
public import Lemmata.RiemannianGD.Defs

@[expose] public section

/-!
# The proximal map of a segment of the sphere

On the unit sphere, the metric projection onto a short arc of a great circle is not
nonexpansive, and half the squared distance to the arc (the Moreau envelope of its indicator)
is not geodesically convex: two points at distance `r` from the arc, on the same side, have a
midpoint at distance more than `r` from it.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian Lemmata.ConstantCurvature Real
open scoped RealInnerProductSpace

section SphereSegment

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem unit_of_inner {u : V} (h : ⟪u, u⟫ = 1) : ‖u‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)

/-- The distance of two points of the sphere is at most `s ∈ [0, π]` if the cosine of `s` is at
most their inner product. -/
theorem Sphere.dist_le_of_cos {x y : Sphere V} {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ π)
    (h : cos s ≤ ⟪x.vec, y.vec⟫) : dist x y ≤ s := by
  rw [← Sphere.cos_dist] at h
  by_contra hlt
  rw [not_le] at hlt
  have := strictAntiOn_cos ⟨hs, hu⟩ ⟨dist_nonneg, Sphere.dist_le_pi x y⟩ hlt
  linarith

/-- The distance of two points of the sphere is at least `s ∈ [0, π]` if their inner product is at
most the cosine of `s`. -/
theorem Sphere.le_dist_of_cos {x y : Sphere V} {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ π)
    (h : ⟪x.vec, y.vec⟫ ≤ cos s) : s ≤ dist x y := by
  rw [← Sphere.cos_dist] at h
  by_contra hlt
  rw [not_le] at hlt
  have := strictAntiOn_cos ⟨dist_nonneg, Sphere.dist_le_pi x y⟩ ⟨hs, hu⟩ hlt
  linarith

/-- Three orthonormal vectors. -/
def Frame3 (e₁ e₂ e₃ : V) : Prop :=
  ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₃, e₃⟫ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0

variable {e₁ e₂ e₃ : V}

/-- The vector `cos θ e₁ + sin θ e₂`. -/
noncomputable def arcVec (e₁ e₂ : V) (θ : ℝ) : V := cos θ • e₁ + sin θ • e₂

/-- The vector `cos r (cos θ e₁ + sin θ e₂) + sin r e₃`. -/
noncomputable def liftVec (e₁ e₂ e₃ : V) (θ r : ℝ) : V := cos r • arcVec e₁ e₂ θ + sin r • e₃

theorem inner_arc_arc (h : Frame3 e₁ e₂ e₃) (θ φ : ℝ) :
    ⟪arcVec e₁ e₂ θ, arcVec e₁ e₂ φ⟫ = cos (θ - φ) := by
  obtain ⟨h1, h2, -, h12, -, -⟩ := h
  simp only [arcVec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h1, h2, h12, real_inner_comm e₁ e₂, cos_sub]
  ring

theorem inner_e3_arc (h : Frame3 e₁ e₂ e₃) (φ : ℝ) : ⟪e₃, arcVec e₁ e₂ φ⟫ = 0 := by
  have h31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact h.2.2.2.2.1
  have h32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact h.2.2.2.2.2
  simp only [arcVec, inner_add_right, real_inner_smul_right, h31, h32]
  ring

theorem inner_lift_arc (h : Frame3 e₁ e₂ e₃) (θ r φ : ℝ) :
    ⟪liftVec e₁ e₂ e₃ θ r, arcVec e₁ e₂ φ⟫ = cos r * cos (θ - φ) := by
  rw [liftVec, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_arc_arc h,
    inner_e3_arc h]
  ring

theorem inner_lift_lift (h : Frame3 e₁ e₂ e₃) (θ φ r : ℝ) :
    ⟪liftVec e₁ e₂ e₃ θ r, liftVec e₁ e₂ e₃ φ r⟫ = cos r ^ 2 * cos (θ - φ) + sin r ^ 2 := by
  have h3 := h.2.2.1
  have e : ⟪arcVec e₁ e₂ θ, e₃⟫ = 0 := by rw [real_inner_comm]; exact inner_e3_arc h θ
  simp only [liftVec, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_arc_arc h, e, inner_e3_arc h, h3]
  ring

/-- The point `cos θ e₁ + sin θ e₂` of the sphere. -/
noncomputable def arcPt (h : Frame3 e₁ e₂ e₃) (θ : ℝ) : Sphere V :=
  ⟨arcVec e₁ e₂ θ, unit_of_inner (by rw [inner_arc_arc h, sub_self, cos_zero])⟩

/-- The point `cos r (cos θ e₁ + sin θ e₂) + sin r e₃` of the sphere. -/
noncomputable def liftPt (h : Frame3 e₁ e₂ e₃) (θ r : ℝ) : Sphere V :=
  ⟨liftVec e₁ e₂ e₃ θ r, unit_of_inner (by
    rw [inner_lift_lift h, sub_self, cos_zero, mul_one]; exact cos_sq_add_sin_sq r)⟩

theorem interp_cos (A δ t : ℝ) :
    sin ((1 - t) * δ) * cos A + sin (t * δ) * cos (A + δ) = sin δ * cos (A + t * δ) := by
  rw [show (1 - t) * δ = δ - t * δ by ring, sin_sub, cos_add, cos_add]
  ring

theorem interp_sin (A δ t : ℝ) :
    sin ((1 - t) * δ) * sin A + sin (t * δ) * sin (A + δ) = sin δ * sin (A + t * δ) := by
  rw [show (1 - t) * δ = δ - t * δ by ring, sin_sub, sin_add, sin_add]
  ring

/-- Interpolation on the great circle of `e₁`, `e₂`. -/
theorem slerp_arc (θ₁ δ t : ℝ) (hδ : sin δ ≠ 0) :
    (sin ((1 - t) * δ) / sin δ) • arcVec e₁ e₂ θ₁ + (sin (t * δ) / sin δ) • arcVec e₁ e₂ (θ₁ + δ) =
      arcVec e₁ e₂ (θ₁ + t * δ) := by
  have h1 : cos (θ₁ + t * δ) =
      sin ((1 - t) * δ) / sin δ * cos θ₁ + sin (t * δ) / sin δ * cos (θ₁ + δ) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ]
    linarith [interp_cos θ₁ δ t]
  have h2 : sin (θ₁ + t * δ) =
      sin ((1 - t) * δ) / sin δ * sin θ₁ + sin (t * δ) / sin δ * sin (θ₁ + δ) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ]
    linarith [interp_sin θ₁ δ t]
  rw [arcVec, arcVec, arcVec, h1, h2]
  module

theorem dist_arc (h : Frame3 e₁ e₂ e₃) {θ φ : ℝ} (hθφ : |θ - φ| ≤ π) :
    dist (arcPt h θ) (arcPt h φ) = |θ - φ| :=
  Sphere.dist_of_cos (abs_nonneg _) hθφ (by
    change ⟪arcVec e₁ e₂ θ, arcVec e₁ e₂ φ⟫ = _
    rw [inner_arc_arc h, cos_abs])

end SphereSegment

section Example

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e₁ e₂ e₃ : V} (h : Frame3 e₁ e₂ e₃) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
  (har : a + r < π / 2)

include ha hr har in
theorem arc_mem {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) :
    dist (arcPt h θ) (arcPt h 0) ≤ a + r := by
  apply Sphere.dist_le_of_cos (by linarith) (by linarith [pi_pos, har])
  change cos (a + r) ≤ ⟪arcVec e₁ e₂ θ, arcVec e₁ e₂ 0⟫
  rw [inner_arc_arc h, sub_zero, ← cos_abs θ]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos, har])
    (by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2])

include ha hr har in
theorem lift_mem {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) :
    dist (liftPt h θ r) (arcPt h 0) ≤ a + r := by
  apply Sphere.dist_le_of_cos (by linarith) (by linarith [pi_pos, har])
  change cos (a + r) ≤ ⟪liftVec e₁ e₂ e₃ θ r, arcVec e₁ e₂ 0⟫
  rw [inner_lift_arc h, sub_zero, cos_add]
  have hc : cos a ≤ cos θ := by
    rw [← cos_abs θ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos, har])
      (by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2])
  have hcr : 0 ≤ cos r := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hsa : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith [pi_pos])
  have hsr : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr.le (by linarith [pi_pos])
  nlinarith [mul_le_mul_of_nonneg_left hc hcr, mul_nonneg hsa hsr]

/-- A point `cos θ e₁ + sin θ e₂`, `|θ| ≤ a`, of the cap of radius `a + r` around `e₁`. -/
noncomputable def capArc {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) :
    Sphere.Cap (arcPt h 0) (a + r) har :=
  ⟨arcPt h θ, arc_mem h ha hr har hθ⟩

/-- The point at distance `r` from `capArc θ` in the direction `e₃`. -/
noncomputable def capLift {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) :
    Sphere.Cap (arcPt h 0) (a + r) har :=
  ⟨liftPt h θ r, lift_mem h ha hr har hθ⟩

/-- The arc `{cos θ e₁ + sin θ e₂ : |θ| ≤ a}` in the cap. -/
def arcSet : Set (Sphere.Cap (arcPt h 0) (a + r) har) :=
  {p | ∃ θ ∈ Set.Icc (-a) a, p.point = arcPt h θ}

include hr in
/-- **The arc is geodesically convex** in the cap. -/
theorem arcSet_gConvex : GConvexSet (arcSet h har) := by
  rintro p ⟨θ₁, hθ₁, hp⟩ q ⟨θ₂, hθ₂, hq⟩ t ht
  have hab : |θ₁ - θ₂| ≤ π := by
    rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, pi_pos, har]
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
      rw [← habs, abs_lt]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, pi_pos, har]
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

omit [InnerProductSpace ℝ V] in
theorem neg_mem_Icc (ha : 0 < a) : -a ∈ Set.Icc (-a) a := ⟨le_rfl, by linarith⟩

theorem pos_mem_Icc (ha : 0 < a) : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩

include ha hr har in
/-- A lifted point is at distance `r` from the arc point below it and at least `r` from every
point of the arc. -/
theorem dist_lift_arc (θ φ : ℝ) :
    r ≤ dist (liftPt h θ r) (arcPt h φ) ∧ dist (liftPt h θ r) (arcPt h θ) = r := by
  have hcr : 0 ≤ cos r := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hr0 : 0 ≤ r := by linarith
  have hrπ : r ≤ π := by linarith [pi_pos]
  constructor
  · apply Sphere.le_dist_of_cos hr0 hrπ
    change ⟪liftVec e₁ e₂ e₃ θ r, arcVec e₁ e₂ φ⟫ ≤ cos r
    rw [inner_lift_arc h]
    nlinarith [cos_le_one (θ - φ)]
  · apply Sphere.dist_of_cos hr0 hrπ
    change ⟪liftVec e₁ e₂ e₃ θ r, arcVec e₁ e₂ θ⟫ = cos r
    rw [inner_lift_arc h, sub_self, cos_zero, mul_one]

include ha hr in
/-- **The projections of the two lifted points** are the endpoints of the arc. -/
theorem lift_projection {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) :
    IsProjection (arcSet h har) (capLift h ha hr har hθ) (capArc h ha hr har hθ) := by
  refine ⟨⟨θ, hθ, rfl⟩, ?_⟩
  rintro y ⟨φ, hφ, hy⟩
  rw [dist_comm, dist_comm y, Sphere.Cap.dist_eq, Sphere.Cap.dist_eq, hy]
  change dist (liftPt h θ r) (arcPt h θ) ≤ dist (liftPt h θ r) (arcPt h φ)
  rw [(dist_lift_arc h ha hr har θ θ).2]
  exact (dist_lift_arc h ha hr har θ φ).1

include ha hr in
/-- **The lifted points are closer than their projections**: the projection onto the arc is
not nonexpansive. -/
theorem lift_closer :
    dist (capLift h ha hr har (neg_mem_Icc ha)) (capLift h ha hr har (pos_mem_Icc ha)) <
      dist (capArc h ha hr har (neg_mem_Icc ha)) (capArc h ha hr har (pos_mem_Icc ha)) := by
  have h2a : |-a - a| ≤ π := by
    rw [abs_le]; constructor <;> linarith [pi_pos]
  rw [Sphere.Cap.dist_eq, Sphere.Cap.dist_eq]
  change dist (liftPt h (-a) r) (liftPt h a r) < dist (arcPt h (-a)) (arcPt h a)
  rw [dist_arc h h2a, show -a - a = -(2 * a) by ring, abs_neg, abs_of_pos (by linarith)]
  by_contra hge
  rw [not_lt] at hge
  have hcos := cos_le_cos_of_nonneg_of_le_pi (by linarith) (Sphere.dist_le_pi _ _) hge
  rw [Sphere.cos_dist] at hcos
  change ⟪liftVec e₁ e₂ e₃ (-a) r, liftVec e₁ e₂ e₃ a r⟫ ≤ cos (2 * a) at hcos
  rw [inner_lift_lift h, show -a - a = -(2 * a) by ring, cos_neg] at hcos
  have hs : 0 < sin r := sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])
  have hc : cos (2 * a) < 1 := by
    have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨by linarith, by linarith [pi_pos]⟩
      (by linarith : (0 : ℝ) < 2 * a)
    rwa [cos_zero] at this
  nlinarith [sin_sq_add_cos_sq r, mul_pos hs hs]

include ha hr in
/-- The Moreau envelope of the indicator of the arc is `r² / 2` at a lifted point. -/
theorem moreau_lift {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) :
    moreauEnvelope (arcSet h har) (fun _ => 0) 1 (capLift h ha hr har hθ) = r ^ 2 / 2 := by
  have hne : Nonempty (arcSet h har) := ⟨⟨capArc h ha hr har hθ, θ, hθ, rfl⟩⟩
  apply le_antisymm
  · have hb : BddBelow (Set.range fun z : arcSet h har =>
        (fun _ => (0 : ℝ)) (z : Sphere.Cap (arcPt h 0) (a + r) har) +
          dist (z : Sphere.Cap (arcPt h 0) (a + r) har) (capLift h ha hr har hθ) ^ 2 / (2 * 1)) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩
    have := ciInf_le hb ⟨capArc h ha hr har hθ, θ, hθ, rfl⟩
    refine this.trans (le_of_eq ?_)
    change 0 + dist (capArc h ha hr har hθ) (capLift h ha hr har hθ) ^ 2 / (2 * 1) = r ^ 2 / 2
    rw [dist_comm, Sphere.Cap.dist_eq]
    change 0 + dist (liftPt h θ r) (arcPt h θ) ^ 2 / (2 * 1) = r ^ 2 / 2
    rw [(dist_lift_arc h ha hr har θ θ).2]
    ring
  · apply le_ciInf
    rintro ⟨z, φ, hφ, hz⟩
    change r ^ 2 / 2 ≤ 0 + dist z (capLift h ha hr har hθ) ^ 2 / (2 * 1)
    rw [dist_comm, Sphere.Cap.dist_eq, hz]
    change r ^ 2 / 2 ≤ 0 + dist (liftPt h θ r) (arcPt h φ) ^ 2 / (2 * 1)
    have h1 := (dist_lift_arc h ha hr har θ φ).1
    have : r ^ 2 ≤ dist (liftPt h θ r) (arcPt h φ) ^ 2 := pow_le_pow_left₀ hr.le h1 2
    linarith

include ha hr in
/-- The Moreau envelope of the indicator of the arc exceeds `r² / 2` at the midpoint of the two
lifted points. -/
theorem moreau_midpoint :
    r ^ 2 / 2 < moreauEnvelope (arcSet h har) (fun _ => 0) 1
      (geodesic (capLift h ha hr har (neg_mem_Icc ha)) (capLift h ha hr har (pos_mem_Icc ha))
        (1 / 2)) := by
  set L₁ := capLift h ha hr har (neg_mem_Icc ha) with hL₁
  set L₂ := capLift h ha hr har (pos_mem_Icc ha) with hL₂
  have hcr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])
  have hc2a : cos (2 * a) < 1 := by
    have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨by linarith, by linarith [pi_pos]⟩
      (by linarith : (0 : ℝ) < 2 * a)
    rwa [cos_zero] at this
  have hin : ⟪L₁.point.vec, L₂.point.vec⟫ = cos r ^ 2 * cos (2 * a) + sin r ^ 2 := by
    change ⟪liftVec e₁ e₂ e₃ (-a) r, liftVec e₁ e₂ e₃ a r⟫ = _
    rw [inner_lift_lift h, show -a - a = -(2 * a) by ring, cos_neg]
  have hin1 : cos r ^ 2 * cos (2 * a) + sin r ^ 2 < 1 := by
    nlinarith [sin_sq_add_cos_sq r, mul_pos hcr hcr]
  set d := dist L₁ L₂ with hd
  have hd0 : 0 < d := by
    rw [hd, dist_pos]
    intro he
    have : ⟪L₁.point.vec, L₂.point.vec⟫ = 1 := by rw [he, Sphere.self]
    linarith
  have hdπ : d < π := by
    rw [hd, Sphere.Cap.dist_eq]
    exact Sphere.Cap.short L₁ L₂
  have hcosd : cos d = cos r ^ 2 * cos (2 * a) + sin r ^ 2 := by
    rw [hd, Sphere.Cap.dist_eq, Sphere.cos_dist, hin]
  have hch : 0 < cos (d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsh : 0 < sin (d / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- the midpoint
  have hm : (geodesic L₁ L₂ (1 / 2)).point.vec =
      (1 / (2 * cos (d / 2))) • (L₁.point.vec + L₂.point.vec) := by
    rw [Sphere.Cap.geodesic_vec L₁ L₂ hd0 ⟨by norm_num, by norm_num⟩, ← hd,
      show (1 - 1 / 2 : ℝ) * d = d / 2 by ring, show (1 / 2 : ℝ) * d = d / 2 by ring,
      ← smul_add]
    congr 1
    rw [show d = 2 * (d / 2) by ring, sin_two_mul, show 2 * (d / 2) / 2 = d / 2 by ring]
    field_simp
  set K := cos r * cos a / cos (d / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKr : K < cos r := by
    rw [hK, div_lt_iff₀ hch]
    have h1 : cos a < cos (d / 2) := by
      have hsq : cos (d / 2) ^ 2 = 1 / 2 + cos d / 2 := by rw [cos_sq, show 2 * (d / 2) = d by ring]
      rw [hcosd, cos_two_mul] at hsq
      have hca1 : cos a ^ 2 < 1 := by
        have := cos_sq_add_sin_sq a
        have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
        nlinarith
      have : cos a ^ 2 < cos (d / 2) ^ 2 := by
        nlinarith [sin_sq_add_cos_sq r, mul_pos hsr hsr]
      nlinarith
    nlinarith
  have hK1 : K ≤ 1 := by linarith [cos_le_one r]
  set δ₀ := arccos K with hδ₀
  have hcδ : cos δ₀ = K := cos_arccos (by linarith) hK1
  have hδ₀π : δ₀ ≤ π := arccos_le_pi K
  have hδ₀0 : 0 ≤ δ₀ := arccos_nonneg K
  have hrδ : r < δ₀ := by
    by_contra hle
    rw [not_lt] at hle
    have := cos_le_cos_of_nonneg_of_le_pi hδ₀0 (by linarith [pi_pos]) hle
    linarith
  -- every point of the arc is at distance at least δ₀ from the midpoint
  have hfar : ∀ φ, δ₀ ≤ dist (geodesic L₁ L₂ (1 / 2)).point (arcPt h φ) := by
    intro φ
    apply Sphere.le_dist_of_cos hδ₀0 hδ₀π
    rw [hcδ, hm, real_inner_smul_left, inner_add_left]
    change 1 / (2 * cos (d / 2)) * (⟪liftVec e₁ e₂ e₃ (-a) r, arcVec e₁ e₂ φ⟫ +
      ⟪liftVec e₁ e₂ e₃ a r, arcVec e₁ e₂ φ⟫) ≤ K
    rw [inner_lift_arc h, inner_lift_arc h, show -a - φ = -(a + φ) by ring, cos_neg, cos_add,
      cos_sub, hK]
    have e : 1 / (2 * cos (d / 2)) * (cos r * (cos a * cos φ - sin a * sin φ) +
        cos r * (cos a * cos φ + sin a * sin φ)) = cos r * cos a * cos φ / cos (d / 2) := by
      field_simp
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hch.le
    have hφ := cos_le_one φ
    nlinarith [mul_nonneg hcr.le hca.le]
  have hne : Nonempty (arcSet h har) := ⟨⟨capArc h ha hr har (neg_mem_Icc ha), -a, neg_mem_Icc ha, rfl⟩⟩
  have hlow : δ₀ ^ 2 / 2 ≤ moreauEnvelope (arcSet h har) (fun _ => 0) 1
      (geodesic L₁ L₂ (1 / 2)) := by
    apply le_ciInf
    rintro ⟨z, φ, hφ, hz⟩
    change δ₀ ^ 2 / 2 ≤ 0 + dist z (geodesic L₁ L₂ (1 / 2)) ^ 2 / (2 * 1)
    rw [dist_comm, Sphere.Cap.dist_eq, hz]
    have := pow_le_pow_left₀ hδ₀0 (hfar φ) 2
    linarith
  have : r ^ 2 < δ₀ ^ 2 := pow_lt_pow_left₀ hrδ hr.le two_ne_zero
  linarith

include ha hr in
/-- **The Moreau envelope of the arc is not geodesically convex.** -/
theorem moreau_not_gConvex :
    ¬GeodesicallyConvexOn Set.univ (moreauEnvelope (arcSet h har) (fun _ => 0) 1) := by
  intro hconv
  have h1 := hconv (capLift h ha hr har (neg_mem_Icc ha)) trivial
    (capLift h ha hr har (pos_mem_Icc ha)) trivial (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [moreau_lift h ha hr har (neg_mem_Icc ha), moreau_lift h ha hr har (pos_mem_Icc ha)] at h1
  have h2 := moreau_midpoint h ha hr har
  linarith

end Example

/-- **Remark 16 on the sphere**, packaged: in a real inner product space with three orthonormal
vectors there are a cap, a geodesically convex arc `X` in it and points `x̂`, `ŷ` with metric
projections `x`, `y` onto `X` such that `d(x̂, ŷ) < d(x, y)`, and the Moreau envelope of the
indicator of `X` is not geodesically convex. -/
theorem sphere_arc_prox_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e₁ e₂ e₃ : V) (h1 : ⟪e₁, e₁⟫ = 1) (h2 : ⟪e₂, e₂⟫ = 1) (h3 : ⟪e₃, e₃⟫ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) :
    ∃ (c : Sphere V) (R : ℝ) (hR : R < π / 2) (X : Set (c.Cap R hR)) (x y xh yh : c.Cap R hR),
      GConvexSet X ∧ IsProjection X xh x ∧ IsProjection X yh y ∧ dist xh yh < dist x y ∧
        ¬GeodesicallyConvexOn Set.univ (moreauEnvelope X (fun _ => 0) 1) := by
  have h : Frame3 e₁ e₂ e₃ := ⟨h1, h2, h3, h12, h13, h23⟩
  have ha : (0 : ℝ) < π / 8 := by positivity
  have har : π / 8 + π / 8 < π / 2 := by linarith [pi_pos]
  exact ⟨arcPt h 0, π / 8 + π / 8, har, arcSet h har, capArc h ha ha har (neg_mem_Icc ha),
    capArc h ha ha har (pos_mem_Icc ha), capLift h ha ha har (neg_mem_Icc ha),
    capLift h ha ha har (pos_mem_Icc ha), arcSet_gConvex h ha har,
    lift_projection h ha ha har _, lift_projection h ha ha har _, lift_closer h ha ha har,
    moreau_not_gConvex h ha ha har⟩

end Lemmata.RiemannianGD
