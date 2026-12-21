module

public import Lemmata.RiemannianMinMax.Proof.WeakStationarity
public import Lemmata.RiemannianGD.Main

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration Lemmata.RiemannianGD
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
private theorem sq_dist_diff_le {x y z : M} {D : ℝ} (hx : dist z x ≤ D) (hy : dist z y ≤ D) :
    dist z x ^ 2 - dist z y ^ 2 ≤ 2 * D * dist x y := by
  have ht := dist_triangle z y x
  rw [dist_comm y x] at ht
  have h₁ := mul_le_mul_of_nonneg_right (show dist z x - dist z y ≤ dist x y by linarith only [ht])
    (show 0 ≤ dist z x + dist z y by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show dist z x + dist z y ≤ 2 * D by linarith only [hx, hy])
    (dist_nonneg (x := x) (y := y))
  nlinarith only [h₁, h₂]

/-- The Hölder estimate on exact proximal points, from strong growth at both centers.
Only the distances from the two witnesses to the two centers must be bounded. -/
theorem weak_prox_holder {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {γ ρ D : ℝ} (hγ : 0 < γ) (hν : 0 < γ⁻¹ - ρ)
    (hf : StronglyGeodesicallyConvexOn X f (-ρ)) {x y p q : M}
    (hp : IsProximalPoint X f γ x p) (hq : IsProximalPoint X f γ y q)
    (hpX : dist p x ≤ D) (hpY : dist p y ≤ D) (hqX : dist q x ≤ D) (hqY : dist q y ≤ D) :
    dist p q ^ 2 ≤ 2 * D * dist x y / (γ * (γ⁻¹ - ρ)) := by
  have hpx := (weak_prox_modulus hL hκ hγ hf x).add_le_of_isMinOn hX hp.1 hp.2 hq.1
  have hqy := (weak_prox_modulus hL hκ hγ hf y).add_le_of_isMinOn hX hq.1 hq.2 hp.1
  have he (r : ℝ) : r / (2 * γ) = γ⁻¹ * r / 2 := by ring
  have hb₁ := mul_le_mul_of_nonneg_left (sq_dist_diff_le hqX hqY) (inv_nonneg.mpr hγ.le)
  have hb₂ := mul_le_mul_of_nonneg_left (sq_dist_diff_le hpY hpX) (inv_nonneg.mpr hγ.le)
  rw [dist_comm y x] at hb₂
  rw [show proxValue f γ x p = f p + dist p x ^ 2 / (2 * γ) from rfl,
    show proxValue f γ x q = f q + dist q x ^ 2 / (2 * γ) from rfl, he, he] at hpx
  rw [show proxValue f γ y p = f p + dist p y ^ 2 / (2 * γ) from rfl,
    show proxValue f γ y q = f q + dist q y ^ 2 / (2 * γ) from rfl, he, he, dist_comm q p] at hqy
  have hmain : (γ⁻¹ - ρ) * dist p q ^ 2 ≤ γ⁻¹ * (2 * D * dist x y) := by
    linarith only [hpx, hqy, hb₁, hb₂]
  rw [le_div_iff₀ (mul_pos hγ hν)]
  have hl := mul_le_mul_of_nonneg_left hmain hγ.le
  have hmul := mul_inv_cancel₀ hγ.ne'
  calc
    dist p q ^ 2 * (γ * (γ⁻¹ - ρ)) = γ * ((γ⁻¹ - ρ) * dist p q ^ 2) := by ring
    _ ≤ γ * (γ⁻¹ * (2 * D * dist x y)) := hl
    _ = _ := by rw [← mul_assoc, hmul, one_mul]

/-- Weakly convex Moreau first-order remainder, relative to the proximal log field.
The lower error is order `d(x,y)^(3/2)` under a uniform local distance bound. -/
theorem weak_moreau_remainder {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {γ ρ D : ℝ}
    (hγ : 0 < γ) (hν : 0 < γ⁻¹ - ρ) (hf : StronglyGeodesicallyConvexOn X f (-ρ)) {x y p q : M}
    (hp : IsProximalPoint X f γ x p) (hq : IsProximalPoint X f γ y q)
    (hpX : dist p x ≤ D) (hpY : dist p y ≤ D) (hqX : dist q x ≤ D) (hqY : dist q y ≤ D) : (
    let t := dist x y
    let R := moreauEnvelope X f γ y - moreauEnvelope X f γ x - ⟪-(γ⁻¹ • logMap x p), logMap x y⟫
    0 - (Real.sqrt (2 * D * t / (γ * (γ⁻¹ - ρ))) * t / γ) ≤ R ∧ R ≤ zeta κmin D / (2 * γ) * t ^ 2) := by
  intro t R
  have hD : 0 ≤ D := dist_nonneg.trans hpX
  have ht : 0 ≤ t := dist_nonneg
  have hpos : 0 ≤ 2 * D * t / (γ * (γ⁻¹ - ρ)) := by positivity
  have hdist := (Real.le_sqrt dist_nonneg hpos).mpr
    (weak_prox_holder hL hκ hX hγ hν hf hp hq hpX hpY hqX hqY)
  have hw : ‖logMap x q - logMap x p‖ ≤ dist q p := hL.norm_logMap_sub_le hκ x q p
  have hi := real_inner_le_norm (logMap x q - logMap x p) (logMap x y)
  rw [norm_logMap, inner_sub_left] at hi
  have hj := hi.trans (mul_le_mul_of_nonneg_right (hw.trans (dist_comm p q ▸ hdist)) ht)
  have hmb := moreauEnvelope_le (z := q) hp hq.1
  have hlo := hL.of_nonpos hκ x y q
  rw [dist_comm q x] at hmb
  have hd := mul_le_mul_of_nonneg_left hlo (show 0 ≤ γ⁻¹ / 2 by positivity)
  have hj' := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hγ.le)
  have er (s : ℝ) : s / (2 * γ) = γ⁻¹ / 2 * s := by ring
  constructor
  · change 0 - (Real.sqrt (2 * D * t / (γ * (γ⁻¹ - ρ))) * t / γ) ≤
      moreauEnvelope X f γ y - moreauEnvelope X f γ x - ⟪-(γ⁻¹ • logMap x p), logMap x y⟫
    rw [moreauEnvelope_eq hq, dist_comm q y, inner_neg_left, real_inner_smul_left, er, div_eq_mul_inv]
    rw [er] at hmb
    rw [← real_inner_comm (logMap x y) (logMap x q)] at hd
    nlinarith only [hmb, hd, hj', mul_nonneg (inv_nonneg.mpr hγ.le) (sq_nonneg t)]
  · have h := moreau_smooth_aux hU hγ hp hq
    have hz' := zeta_mono κmin dist_nonneg (dist_comm p x ▸ hpX)
    have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz' (by positivity : 0 ≤ 2 * γ)) (sq_nonneg t)
    change moreauEnvelope X f γ y - moreauEnvelope X f γ x - ⟪-(γ⁻¹ • logMap x p), logMap x y⟫ ≤ _
    linarith only [h, hb]

end Lemmata.RiemannianMinMax
