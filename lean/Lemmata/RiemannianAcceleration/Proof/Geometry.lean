module

public import Lemmata.RiemannianAcceleration.Proof.Mirror

@[expose] public section

/-!
# The tangent projection and the two changes of base

Coupling pays for the later expansion of the potential. Moving toward the clipped vector
pays a credit, from the difference between `ξ` and `ζ(2D)`. The inexact moving-quadratic
inequality bounds the cost of changing base to the new output, and this cost is no larger
than the credit.
-/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

section Tangent

variable {V : Type v} [NormedAddCommGroup V]

/-- The clipped vector belongs to the tangent ball. -/
theorem radialClip_norm_le [NormedSpace ℝ V] (z : V) {D : ℝ} (hD : 0 ≤ D) :
    ‖radialClip D z‖ ≤ D := by
  by_cases hz : ‖z‖ ≤ D
  · simp [radialClip, hz]
  · have hn := (lt_of_le_of_lt hD (lt_of_not_ge hz)).ne'
    simp only [radialClip, hz, ite_false, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hD (norm_nonneg _)), div_mul_cancel₀ _ hn, le_refl]

variable [InnerProductSpace ℝ V]

/-- The radial formula is the tangent-ball projection: it satisfies the squared-distance
projection inequality against every vector in the ball. -/
theorem radialClip_sq_dist_le (z p : V) {D : ℝ} (hD : 0 ≤ D) (hp : ‖p‖ ≤ D) :
    ‖radialClip D z - p‖ ^ 2 + ‖z - radialClip D z‖ ^ 2 ≤ ‖z - p‖ ^ 2 := by
  by_cases hz : ‖z‖ ≤ D
  · simp [radialClip, hz]
  have hn := lt_of_le_of_lt hD (lt_of_not_ge hz)
  let c := D / ‖z‖
  have hc : 0 ≤ c := div_nonneg hD hn.le
  have hc1 : c ≤ 1 := (div_le_one hn).mpr (lt_of_not_ge hz).le
  have he : c * ‖z‖ = D := div_mul_cancel₀ _ hn.ne'
  have hi : ⟪z, p⟫ ≤ c * ‖z‖ ^ 2 := calc
    _ ≤ ‖z‖ * ‖p‖ := real_inner_le_norm _ _
    _ ≤ ‖z‖ * D := mul_le_mul_of_nonneg_left hp hn.le
    _ = _ := by rw [← he]; ring
  have hs := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hc1)
  simp only [radialClip, hz, ite_false]
  change ‖c • z - p‖ ^ 2 + ‖z - c • z‖ ^ 2 ≤ ‖z - p‖ ^ 2
  have hsub : z - c • z = (1 - c) • z := by rw [sub_smul, one_smul]
  simp only [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left]
  nlinarith only [hs]

private theorem radialClip_energy_le {ξ D : ℝ} (hξ : 1 ≤ ξ) (hD : 0 ≤ D) (z p : V)
    (hp : ‖p‖ ≤ D) : dualEnergy ξ (radialClip D z) p ≤ dualEnergy ξ z p := by
  have h1 := radialClip_sq_dist_le z p hD hp
  have h2 := radialClip_sq_dist_le z 0 hD (by simpa only [norm_zero])
  simp only [sub_zero] at h2
  have h3 : ‖radialClip D z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    linarith only [h2, sq_nonneg ‖z - radialClip D z‖]
  unfold dualEnergy
  linarith only [h1, sq_nonneg ‖z - radialClip D z‖,
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hξ)]

end Tangent

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- On a space with an exponential map, the carried vector is exactly the logarithm in
Algorithm 1, looking toward the point represented by the clipped dual vector. -/
theorem moveDual_eq_logMap_expMap [HasExpMap M T] {yp x : M} {w : T yp} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : logMap yp x = α • w) :
    moveDual yp x w = logMap x (expMap yp w) := by
  have he : x = geodesic yp (expMap yp w) α := (logMap_injective yp) (by
    rw [hx, logMap_geodesic _ _ hα, logMap_expMap])
  rw [moveDual, transport_add_logMap hx]
  rw [he, logMap_geodesic_end _ _ hα, logMap_expMap]

/-- The center is at most `2D` from any point of the feasible set. -/
theorem riemacon_center_dist_le {D α : ℝ} (hD : 0 ≤ D) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {yp x p : M} {w : T yp} (hx : logMap yp x = α • radialClip D w)
    (hp : dist yp p ≤ D) : dist x p ≤ 2 * D := by
  have h : dist yp x ≤ D := by
    rw [← norm_logMap, hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα.2).trans (radialClip_norm_le w hD)
  have ht := dist_triangle x yp p
  rw [dist_comm x yp] at ht
  linarith only [ht, h, hp]

/-- The vector identity behind cancellation of the two affine terms. -/
theorem riemacon_coupling_identity {A a : ℝ} (hAa : 0 < A + a) {yp x : M} {w : T yp}
    (hx : logMap yp x = (a / (A + a)) • w) :
    A • logMap x yp + a • moveDual yp x w = 0 := by
  have ht := transport_logMap yp x
  rw [hx, map_smul] at ht
  have e : logMap x yp = -((a / (A + a)) • transport yp x w) := by
    simpa only [neg_neg] using (congrArg (fun z : T x => -z) ht).symm
  have hcoef : -(A * (a / (A + a))) + a * (1 - a / (A + a)) = 0 := by field_simp; ring
  rw [moveDual, transport_add_logMap hx, e, smul_neg, smul_smul, smul_smul, ← neg_smul,
    ← add_smul, hcoef, zero_smul]

private theorem transport_ratio_le {A a r : ℝ} (hA : 0 < A) (ha : 0 < a) (hr : r ≤ 5 / 6)
    (h : 3 / 4 * r * (A + a) ≤ a) : r / (1 - r) ≤ 3 * (a / A) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hA]
  nlinarith only [h, mul_le_mul_of_nonneg_right hr ha.le]

/-- Moving from the previous output to the coupled center pays a credit proportional to the
squared norm of the carried vector. This is shared by the relative- and absolute-error runs. -/
theorem riemacon_exact_transport_credit {κ D ξ A a : ℝ} (hU : CosineUpper M κ) (hD : 0 ≤ D)
    (hξ : riemaconPenalty κ D ≤ ξ) (hA : 0 < A) (ha : 0 < a) {yp x p : M} {w : T yp}
    (hx : logMap yp x = (a / (A + a)) • radialClip D w)
    (hp : dist yp p ≤ D) (hxp : dist x p ≤ 2 * D) :
    let c := moveDual yp x (radialClip D w)
    dualEnergy ξ c (logMap x p) + (ξ - 1) / 4 * (3 * (a / A)) * ‖c‖ ^ 2 ≤
      dualEnergy ξ w (logMap yp p) := by
  let w' := radialClip D w
  let c := moveDual yp x w'
  let ζ := zeta κ (2 * D)
  have hζ : 1 ≤ ζ := one_le_zeta κ (by positivity)
  have hξ' : 4 * ζ - 3 ≤ ξ := hξ
  have hξ1 : 1 ≤ ξ := by linarith only [hζ, hξ']
  have hξζ : ζ ≤ ξ := by linarith only [hζ, hξ']
  have hAa : 0 < A + a := add_pos hA ha
  have hs : a / (A + a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hAa).mpr (by linarith only [hA])⟩
  have h := hU.moving_quadratics yp x p w' hs hx
    ((zeta_mono κ dist_nonneg (by linarith only [hp, hD] : dist yp p ≤ 2 * D)))
    (zeta_mono κ dist_nonneg hxp)
  change ‖c - logMap x p‖ ^ 2 + (ζ - 1) * ‖c‖ ^ 2 ≤
    ‖w' - logMap yp p‖ ^ 2 + (ζ - 1) * ‖w'‖ ^ 2 at h
  have hnc : ‖c‖ = A / (A + a) * ‖w'‖ := by
    change ‖transport yp x w' + logMap x yp‖ = _
    rw [transport_add_logMap hx, norm_smul, norm_transport, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs.2)]
    field_simp
    ring
  have hwc : ‖w'‖ = (1 + a / A) * ‖c‖ := by
    rw [hnc]
    field_simp
  have hscale : 2 * (a / A) * ‖c‖ ^ 2 ≤ ‖w'‖ ^ 2 - ‖c‖ ^ 2 := by
    rw [hwc]
    nlinarith only [mul_nonneg (sq_nonneg (a / A)) (sq_nonneg ‖c‖)]
  have hgain : (ξ - 1) / 4 * (3 * (a / A)) * ‖c‖ ^ 2 ≤
      (ξ - ζ) / 2 * (‖w'‖ ^ 2 - ‖c‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hscale (show 0 ≤ (ξ - ζ) / 2 by positivity)
    have h2 : 3 * (ξ - 1) / 4 ≤ ξ - ζ := by linarith only [hξ']
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (a / A) * ‖c‖ ^ 2 by positivity)
    nlinarith only [h1, h3]
  have hclip := radialClip_energy_le hξ1 hD w (logMap yp p) (by rwa [norm_logMap])
  change dualEnergy ξ w' (logMap yp p) ≤ _ at hclip
  change dualEnergy ξ c (logMap x p) + _ ≤ _
  unfold dualEnergy at hclip ⊢
  linarith only [h, hgain, hclip]

/-- **Lemma 9.** The two changes of base and the clipping step together do not increase the
weighted potential displacement. The scalar `s ∈ [0,1]` is `1 - Δ` in the algorithm. -/
theorem riemacon_transport_energy {κmin κmax D ξ γ A a s : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ) (hγ : 0 < γ) (hA : 0 < A) (ha : 0 < a)
    (hr : ξ * γ / a ≤ 5 / 6) (hW : 3 * γ / 4 * (ξ * A + ξ * a) ≤ a ^ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {yp x y p : M} {w : T yp}
    (hx : logMap yp x = (a / (A + a)) • radialClip D w)
    (hprev : dist yp p ≤ D) (hy : dist y p ≤ D) :
    (let c := moveDual yp x (radialClip D w)
    let m := c - (a / ξ) • proxDirection γ x y
    dualEnergy ξ c (logMap x p) - s * dualEnergy ξ m (logMap x p) ≤
      dualEnergy ξ w (logMap yp p) - s * dualEnergy ξ (moveDual x y m) (logMap y p)) := by
  have hζ : 1 ≤ zeta κmin (2 * D) := one_le_zeta κmin (by positivity)
  have hξ' : 4 * zeta κmin (2 * D) - 3 ≤ ξ := hξ
  have hξ1 : 1 ≤ ξ := by linarith only [hζ, hξ']
  have hξ0 : 0 < ξ := zero_lt_one.trans_le hξ1
  have hξζ : zeta κmin (2 * D) ≤ ξ := by linarith only [hζ, hξ']
  have hAa : 0 < A + a := add_pos hA ha
  have hα : a / (A + a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hAa).mpr (by linarith only [hA])⟩
  have hxp := riemacon_center_dist_le hD hα hx hprev
  let r := ξ * γ / a
  let c := moveDual yp x (radialClip D w)
  let b := (a / (γ * ξ)) • logMap x y
  let m := c - (a / ξ) • proxDirection γ x y
  let C := (ξ - 1) / 4 * (r / (1 - r)) * ‖c‖ ^ 2
  have hrr : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [r]; positivity, hr.trans_lt (by norm_num)⟩
  have hb : logMap x y = r • b := by
    dsimp [r, b]
    rw [smul_smul, show ξ * γ / a * (a / (γ * ξ)) = 1 by field_simp, one_smul]
  have hm : m = b + c := by
    dsimp [m, b, proxDirection]
    rw [smul_neg, sub_neg_eq_add, add_comm, smul_smul]
    congr 1
    field_simp
  have hGeo : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ 2 * D := by
    intro t ht
    apply (hLower.dist_geodesic_le_max hκ x y p ht).trans
    rw [dist_comm p x, dist_comm p y]
    exact max_le hxp (by linarith only [hy, hD])
  have hmoving := moving_quadratics_inexact_le x y p b c hU hH hrr hb hGeo
    (fun h => False.elim ((not_lt.mpr hκ) h)) hξζ
  rw [delta_of_nonpos hκ] at hmoving
  have hum : moveDual x y m = transport x y b + logMap y x + transport x y c := by
    rw [moveDual, hm, map_add]
    abel
  have hcost : dualEnergy ξ (moveDual x y m) (logMap y p) ≤ dualEnergy ξ m (logMap x p) + C := by
    rw [dualEnergy, dualEnergy, hum, hm]
    unfold C
    linarith only [hmoving]
  have hsmall : r / (1 - r) ≤ 3 * (a / A) := by
    apply transport_ratio_le hA ha hr
    apply le_of_mul_le_mul_right _ ha
    have he : (3 / 4 * (ξ * γ / a) * (A + a)) * a = 3 * γ / 4 * (ξ * A + ξ * a) := by
      field_simp
    rw [he, ← sq]
    exact hW
  have hξsub : 0 ≤ ξ - 1 := sub_nonneg.mpr hξ1
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity)
    (div_nonneg hrr.1 (sub_nonneg.mpr hrr.2.le))) (sq_nonneg _)
  have hC : C ≤ (ξ - 1) / 4 * (3 * (a / A)) * ‖c‖ ^ 2 := by
    unfold C
    gcongr
  have hcredit := riemacon_exact_transport_credit hU hD hξ hA ha hx hprev hxp
  change dualEnergy ξ c (logMap x p) + _ ≤ _ at hcredit
  change dualEnergy ξ c (logMap x p) - s * dualEnergy ξ m (logMap x p) ≤ _
  have h1 := mul_le_mul_of_nonneg_left hcost hs.1
  have h2 := mul_le_of_le_one_left hC0 hs.2
  linarith only [hcredit, hC, h1, h2]

end Lemmata.RiemannianAcceleration
