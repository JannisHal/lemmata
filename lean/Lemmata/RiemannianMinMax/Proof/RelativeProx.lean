module

public import Lemmata.RiemannianMinMax.Proof.SmoothProx

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- A feasible warm start from projecting the proximal center is no farther from the exact
solution than the center itself. This needs only the lower comparison. -/
theorem relative_prox_projected_start {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} (hX : GConvexSet X) {a b q : M} (hb : IsProjection X a b) (hq : q ∈ X) :
    dist b q ^ 2 + dist b a ^ 2 ≤ dist q a ^ 2 := by
  have hsc := (hL.stronglyGConvexOn_sqDist_of_nonpos hκ a X).stronglyGeodesicallyConvexOn hX
  have hmin (v : M) (hv : v ∈ X) : dist b a ^ 2 / 2 ≤ dist v a ^ 2 / 2 := by
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (hb.2 v hv) 2) (by norm_num)
  have he := hsc.add_le_of_isMinOn hX hb.1 hmin hq
  linarith only [he]

/-- **Corollary 27, relative inner solve.** Start by projecting the center, then take `n+1`
projected steps. A logarithmic budget independent of the exact minimizer's distance
suffices for the relative Riemacon test. This is a certificate for a supplied inner run. -/
theorem prgd_relative_riemacon_prox {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hLow : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ a, T a}
    {γ L B R Δ : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hB₀ : 0 ≤ B) (hR₀ : 0 ≤ R) (hΔ : 0 < Δ)
    (hc : GConvexOn X h gh) (hs : GSmoothOn X h gh L) {x q : M} (hB : ∀ a ∈ X, dist a x ≤ B)
    (hq : IsProximalPoint X h γ x q) {u z : ℕ → M} (n : ℕ) (hinit : IsProjection X x (u 0)) : (
    let s := (L + zeta κmin B / γ)⁻¹
    IsPRGDRun X (proximalGrad gh γ x) s (n + 1) u z → (∀ k < n + 1, dist (u k) (z k) ≤ R) →
    Real.log (zeta κmin R / (2 * s) / (Δ / (78 * γ))) ≤ (s * γ⁻¹ / zeta κmin R) * n →
    IsRiemaconProx X h γ Δ x q (u (n + 1))) := by
  intro s hrun hR hbudget
  let L' := L + zeta κmin B / γ
  have hL' : 0 < L' := add_pos_of_nonneg_of_pos hL (div_pos (zeta_pos _ hB₀) hγ)
  have hs₀ : 0 < s := inv_pos.mpr hL'
  have hsL : s * L' ≤ 1 := (inv_mul_cancel₀ hL'.ne').le
  have hμ := inv_nonneg.mpr hγ.le
  have hFx := Proof.smooth_prox_fields_aux hU hLow hκ hγ hc hs x hB
  have hrate := Proof.prgd_run_rate hU hLow hκ hX hs₀ hsL hμ hFx.2 hFx.1 hq.1 hrun hR₀ hR
  let A := zeta κmin R / (2 * s)
  have hA : 0 ≤ A := div_nonneg (zeta_pos _ hR₀).le (by positivity)
  have hdist := relative_prox_projected_start hLow hκ hX hinit hq.1
  have hd : dist (u 0) q ^ 2 ≤ dist x q ^ 2 := by
    rw [dist_comm x q]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hdist
  have ht := Proof.prgd_factor_pow_le_exp (κ := κmin) hs₀.le hμ hR₀ n
  rw [neg_mul] at ht
  have hfac : (1 - prgdFraction κmin R s γ⁻¹) ^ n * A ≤ Δ / (78 * γ) := by
    apply (mul_le_mul_of_nonneg_right ht hA).trans
    rw [mul_comm]
    exact Proof.mul_exp_neg_le_of_log_le hA (by positivity) hbudget
  have hθ : 0 ≤ 1 - prgdFraction κmin R s γ⁻¹ := sub_nonneg.mpr (prgdFraction_mem hs₀.le hμ hR₀).2
  have hgap : proxValue h γ x (u (n + 1)) - proxValue h γ x q ≤ (Δ / (78 * γ)) * dist x q ^ 2 :=
    ((hrate.2 n (Nat.lt_succ_self _)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd hA) (pow_nonneg hθ _))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _))
  refine ⟨hq, hrun.mem le_rfl, (sub_le_iff_le_add.mp hgap).trans_eq ?_⟩
  ring

end Lemmata.RiemannianMinMax
