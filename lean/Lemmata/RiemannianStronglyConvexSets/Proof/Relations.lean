module

public import Lemmata.RiemannianStronglyConvexSets.Proof.Euclid

@[expose] public section

/-!
# Relations between the notions of strong convexity

Riemannian strong convexity gives the Riemannian scaling inequality and geodesic strong
convexity; geodesic and double geodesic strong convexity are equivalent up to the constants of
the equivalence of distances, the direction from geodesic to double geodesic strong convexity
using the exponential map.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Riemannian strong convexity gives the Riemannian scaling inequality** with the same
modulus (Proposition 4.1). -/
theorem RiemannianStronglyConvex.scaling {C : Set M} {α : ℝ} (hC : RiemannianStronglyConvex C α)
    (hα : 0 ≤ α) : ScalingInequality C α := by
  intro x hx w v hv hmax
  have h := (hC x hx).scaling hα w (logMap x v) ⟨v, hv, rfl⟩
    (by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz) (logMap x x) ⟨x, hx, rfl⟩
  rwa [logMap_self, sub_zero] at h

/-- **A Riemannian strongly convex set is geodesically convex.** -/
theorem RiemannianStronglyConvex.gConvexSet {C : Set M} {α : ℝ}
    (hC : RiemannianStronglyConvex C α) (hα : 0 ≤ α) : GConvexSet C := by
  intro x hx y hy t ht
  have h0 : ‖(0 : T x)‖ ≤ α * (t * (1 - t)) * ‖logMap x x - logMap x y‖ ^ 2 := by
    rw [norm_zero]
    exact mul_nonneg (mul_nonneg hα (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))) (sq_nonneg _)
  obtain ⟨c, hc, he⟩ := hC x hx (logMap x x) ⟨x, hx, rfl⟩ (logMap x y) ⟨y, hy, rfl⟩ t ht 0 h0
  rw [logMap_self, smul_zero, zero_add, add_zero, ← logMap_geodesic x y ht] at he
  rwa [← logMap_injective x he]

/-- At an interior point `m` of a geodesic, the logarithms of the endpoints are opposite and
`‖log_m x - log_m y‖ = d(x, y)`. -/
theorem norm_logMap_sub_geodesic (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖logMap (geodesic x y t) x - logMap (geodesic x y t) y‖ = dist x y := by
  set m := geodesic x y t
  have h := smul_logMap_geodesic_add x y ht
  set D := logMap m x - logMap m y with hD
  have e1 : logMap m x = t • D := by
    have : logMap m x - t • D = t • logMap m y + (1 - t) • logMap m x := by rw [hD]; module
    exact sub_eq_zero.mp (this.trans h)
  have e2 : logMap m y = (t - 1) • D := by
    have : logMap m y - (t - 1) • D = t • logMap m y + (1 - t) • logMap m x := by rw [hD]; module
    exact sub_eq_zero.mp (this.trans h)
  have n1 : ‖logMap m x‖ = t * ‖D‖ := by
    rw [e1, norm_smul, Real.norm_of_nonneg ht.1]
  have n2 : ‖logMap m y‖ = (1 - t) * ‖D‖ := by
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
    ring
  have d1 : ‖logMap m x‖ = t * dist x y := by
    rw [norm_logMap, dist_comm, dist_left_geodesic x y ht]
  have d2 : ‖logMap m y‖ = (1 - t) * dist x y := by
    rw [norm_logMap, dist_geodesic_right x y ht]
  linarith

/-- **Riemannian strong convexity gives geodesic strong convexity** (Proposition 4.2), with the
modulus `α l / L²`, in every geodesic space: no curvature hypothesis is needed. -/
theorem RiemannianStronglyConvex.geodesicStronglyConvex {C : Set M} {α : ℝ}
    (hC : RiemannianStronglyConvex C α) (hα : 0 ≤ α) {d : M → M → ℝ} {l L : ℝ}
    (hd : DistanceEquivalence d l L) (hl : 0 < l) (hL : 0 < L) :
    GeodesicStronglyConvex d C (α * l / L ^ 2) := by
  intro x hx y hy t ht z hz
  set m := geodesic x y t
  have hm : m ∈ C := hC.gConvexSet hα x hx y hy t ht
  have hcomb : (1 - t) • logMap m x + t • logMap m y = 0 := by
    rw [add_comm]; exact smul_logMap_geodesic_add x y ht
  have hpq := norm_logMap_sub_geodesic x y ht
  have hdxy : d x y ^ 2 ≤ L ^ 2 * dist x y ^ 2 := by
    have h1 := hd x y
    rw [norm_logMap] at h1
    have h0 : 0 ≤ d x y := le_trans (mul_nonneg hl.le dist_nonneg) h1.1
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 h1.2 2
  have htt : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hlog : ‖logMap m z‖ ≤ α * (t * (1 - t)) * ‖logMap m x - logMap m y‖ ^ 2 := by
    rw [hpq]
    have h1 := (hd m z).1
    have h2 : α * l / L ^ 2 * (t * (1 - t)) * d x y ^ 2 ≤ l * (α * (t * (1 - t)) * dist x y ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_left hdxy (mul_nonneg (div_nonneg (mul_nonneg hα hl.le)
        (sq_nonneg L)) htt)
      calc α * l / L ^ 2 * (t * (1 - t)) * d x y ^ 2
          = α * l / L ^ 2 * (t * (1 - t)) * d x y ^ 2 := rfl
        _ ≤ α * l / L ^ 2 * (t * (1 - t)) * (L ^ 2 * dist x y ^ 2) := h3
        _ = l * (α * (t * (1 - t)) * dist x y ^ 2) := by field_simp
    exact le_of_mul_le_mul_left (h1.trans (hz.trans h2)) hl
  obtain ⟨c, hc, he⟩ := hC m hm _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht (logMap m z) hlog
  rw [hcomb, zero_add] at he
  rwa [← logMap_injective m he]

/-- **Double geodesic strong convexity gives geodesic strong convexity** with the modulus
`l α` (Proposition 4.3, second part). -/
theorem DoubleGeodesicStronglyConvex.geodesicStronglyConvex {d : M → M → ℝ} {C : Set M}
    {α l L : ℝ} (hC : DoubleGeodesicStronglyConvex d C α) (hd : DistanceEquivalence d l L)
    (hl : 0 < l) : GeodesicStronglyConvex d C (l * α) := by
  intro x hx y hy t ht z hz
  obtain ⟨c, hc, he⟩ := hC x hx y hy t ht (logMap _ z) (by
    have h1 := (hd (geodesic x y t) z).1
    have : l * ‖logMap (geodesic x y t) z‖ ≤ l * (α * (t * (1 - t)) * d x y ^ 2) := by
      calc l * ‖logMap (geodesic x y t) z‖ ≤ d (geodesic x y t) z := h1
        _ ≤ l * α * (t * (1 - t)) * d x y ^ 2 := hz
        _ = l * (α * (t * (1 - t)) * d x y ^ 2) := by ring
    exact le_of_mul_le_mul_left this hl)
  rwa [← logMap_injective _ he]

/-- **Geodesic strong convexity gives double geodesic strong convexity** with the modulus
`α / L`, in a space with an exponential map (Proposition 4.3, first part). -/
theorem GeodesicStronglyConvex.double [HasExpMap M T] {d : M → M → ℝ} {C : Set M} {α l L : ℝ}
    (hC : GeodesicStronglyConvex d C α) (hd : DistanceEquivalence d l L) (hL : 0 < L) :
    DoubleGeodesicStronglyConvex d C (α / L) := by
  intro x hx y hy t ht z hz
  refine ⟨expMap (geodesic x y t) z, hC x hx y hy t ht _ ?_, logMap_expMap _ z⟩
  calc d (geodesic x y t) (expMap (geodesic x y t) z)
      ≤ L * ‖logMap (geodesic x y t) (expMap (geodesic x y t) z)‖ := (hd _ _).2
    _ = L * ‖z‖ := by rw [logMap_expMap]
    _ ≤ L * (α / L * (t * (1 - t)) * d x y ^ 2) := mul_le_mul_of_nonneg_left hz hL.le
    _ = α * (t * (1 - t)) * d x y ^ 2 := by field_simp

end Lemmata.RiemannianStronglyConvexSets
