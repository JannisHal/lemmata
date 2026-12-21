module

public import Lemmata.RiemannianMinMax.Proof.ProjectedRate
public import Lemmata.RiemannianGD.Main

@[expose] public section

/-!
# Projected gradient descent for the proximal problems of the inexact proximal point method

The second half of Proposition 8 of *Convergence and trade-offs in Riemannian gradient descent
and Riemannian proximal point*: on a Hadamard space projected gradient descent on
`F = f + (L/2) d(·, z)²` reaches the two criteria of the inexact proximal point method after
`O(ζ_D ζ_R log(1/C))` steps.
-/

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Proposition 8 of the entry on gradient descent and the proximal point method, second
half.** Let the cosine inequalities and the Hessian bound hold for `[κmin, κmax]` with
`κmax ≤ 0`. Let `X` be geodesically convex, `z, p ∈ X`, let `D` bound the distances from `z`
along the geodesics between points of `X`, let `f` be convex on `X` with an `L`-Lipschitz
gradient `gf`, and let `p ∈ X` satisfy `gf p = L log_p z`, so that `p` minimizes
`F = f + (L/2) d(·, z)²` over `X`.
Run projected gradient descent on `F` with the gradient `gf - L log_· z`, the step
`1 / (L (1 + ζ_D))` and the start `z`, with trial displacements at most `R`. If
`0 < C ≤ 1/4`, `C (2 (1 + ζ_D)² + 2 Δ β) ≤ Δ β` and
`log(2 / C) ≤ N / ((1 + ζ_D) ζ_R)`, then `x_N` satisfies the two criteria of the inexact
proximal point method for the step from `z` with `η = 1 / L`. -/
theorem prgd_implements {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hLow : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0) {X : Set M} {f : M → ℝ}
    {gf : ∀ x, T x} {L D R C Δ β : ℝ} {z p : M} (hX : GConvexSet X) (hL : 0 < L)
    (hc : GConvexOn X f gf) (hlip : GLipschitzGradOn X gf L) (hz : z ∈ X) (hp : p ∈ X)
    (hD : ∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic a b t) ≤ D)
    (hstat : gf p = L • logMap p z) {x zt : ℕ → M} {N : ℕ}
    (hrun : IsPRGDRun X (fun w => gf w + L • -logMap w z)
      (1 / (L * (1 + zeta κmin D))) N x zt) (hx0 : x 0 = z) (hR : 0 ≤ R)
    (htrial : ∀ k < N, dist (x k) (zt k) ≤ R) (hC : 0 < C) (hC4 : C ≤ 1 / 4) (hΔ : 0 ≤ Δ)
    (hβ : 0 ≤ β) (hCK : C * (2 * (1 + zeta κmin D) ^ 2 + 2 * (Δ * β)) ≤ Δ * β)
    (hN : Real.log (2 / C) ≤ N / ((1 + zeta κmin D) * zeta κmin R)) :
    dist (x N) p ≤ dist z p / 2 ∧
      ‖(1 / L) • gf (x N) - logMap (x N) z‖ ^ 2 ≤ Δ * β * dist (x N) z ^ 2 := by
  have hD0 : 0 ≤ D := by
    have := hD z hz z hz 0 ⟨le_rfl, zero_le_one⟩
    exact dist_nonneg.trans this
  set ζ := zeta κmin D with hζ
  have hζ1 : 1 ≤ ζ := one_le_zeta κmin hD0
  have hζR : 1 ≤ zeta κmin R := one_le_zeta κmin hR
  have hXD : X ⊆ Metric.closedBall z D := fun w hw => by
    have := hD w hw w hw 0 ⟨le_rfl, zero_le_one⟩
    rw [geodesic_zero] at this
    rw [Metric.mem_closedBall, dist_comm]; exact this
  -- the constants of `F`
  set F : M → ℝ := fun w => f w + L * (dist w z ^ 2 / 2) with hF
  set gF : ∀ w, T w := fun w => gf w + L • -logMap w z with hgF
  have hs : GSmoothOn X f gf L := hlip.gSmoothOn (gConvexOn_iff.mp hc) hX
  have hsF : GSmoothOn X F gF (L * (1 + ζ)) := by
    have := hs.add (((hU.gSmoothOn_sqDist z D).mono hXD).smul hL.le)
    have e : L + L * ζ = L * (1 + ζ) := by ring
    rwa [e] at this
  have hcF : StronglyGConvexOn X F gF L := by
    have := (gConvexOn_iff.mp hc).add ((hLow.stronglyGConvexOn_sqDist_of_nonpos hκ z X).smul hL.le)
    rwa [zero_add, mul_one] at this
  set η := 1 / (L * (1 + ζ)) with hη
  have hη0 : 0 < η := by positivity
  have hηL : η * (L * (1 + ζ)) ≤ 1 := by rw [hη, one_div_mul_cancel (by positivity)]
  -- the rate of projected gradient descent
  have hrate := (Proof.prgd_run_rate hU hLow hκ hX hη0 hηL hL.le hsF hcF hp hrun hR htrial).1 N le_rfl
  have hfrac : prgdFraction κmin R η L = 1 / ((1 + ζ) * zeta κmin R) := by
    unfold prgdFraction
    have e : η * L / zeta κmin R = 1 / ((1 + ζ) * zeta κmin R) := by
      rw [hη]; field_simp
    rw [e, min_eq_right]
    rw [div_le_one (by positivity)]; nlinarith
  rw [hfrac, hx0] at hrate
  -- quadratic growth at `p` and the initial gap
  have hgp : gF p = 0 := by
    simp only [hgF, hstat, smul_neg, add_neg_cancel]
  have hgrow : L / 2 * dist (x N) p ^ 2 ≤ F (x N) - F p := by
    have h := hcF p hp (x N) (hrun.mem le_rfl)
    rw [hgp, inner_zero_left, dist_comm] at h
    linarith
  have hgap : F z - F p ≤ L * dist z p ^ 2 := by
    have h := hs p hp z hz
    rw [hstat, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_logMap] at h
    rw [dist_comm p z] at h
    simp only [hF, dist_self, dist_comm p z]
    norm_num
    linarith
  -- the distance criterion
  have hq1 : 1 / ((1 + ζ) * zeta κmin R) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hdist : dist (x N) p ^ 2 ≤ C * dist z p ^ 2 := by
    rcases (dist_nonneg (x := z) (y := p)).eq_or_lt with h0 | hpos
    · have hzp : z = p := dist_eq_zero.mp h0.symm
      have h1 : F z - F p = 0 := by rw [hzp, sub_self]
      have h2 : L / 2 * dist (x N) p ^ 2 ≤ 0 := by
        have := hrate
        rw [h1, mul_zero] at this
        linarith
      rw [← h0]
      nlinarith [sq_nonneg (dist (x N) p)]
    · have hd2 : 0 < dist z p ^ 2 := by positivity
      have hpow := Lemmata.RiemannianGD.pow_mul_le_of_log_le (q := 1 / ((1 + ζ) * zeta κmin R)) (a := 2)
        (ε := C) hq1 two_pos hC (t := N) (by rw [div_mul_eq_mul_div, one_mul]; exact hN)
      have hq0 : 0 ≤ 1 - 1 / ((1 + ζ) * zeta κmin R) := by linarith
      have h3 : L / 2 * dist (x N) p ^ 2 ≤
          (1 - 1 / ((1 + ζ) * zeta κmin R)) ^ N * (L * dist z p ^ 2) :=
        hgrow.trans (hrate.trans (mul_le_mul_of_nonneg_left hgap (pow_nonneg hq0 N)))
      have h4 : dist (x N) p ^ 2 ≤ (1 - 1 / ((1 + ζ) * zeta κmin R)) ^ N * 2 * dist z p ^ 2 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 / L)
        field_simp at this
        nlinarith
      calc dist (x N) p ^ 2 ≤ (1 - 1 / ((1 + ζ) * zeta κmin R)) ^ N * 2 * dist z p ^ 2 := h4
        _ ≤ C * dist z p ^ 2 := mul_le_mul_of_nonneg_right hpow hd2.le
  -- the gradient criterion, as for the composite method
  have hxN : x N ∈ X := hrun.mem le_rfl
  have hstat' : (1 / L) • gf p = logMap p z := by
    rw [hstat, smul_smul, one_div, inv_mul_cancel₀ hL.ne', one_smul]
  have hδ : delta κmax D = 1 := delta_of_nonpos hκ D
  have hmax : max ζ (-delta κmax D) = ζ := max_eq_left (by rw [hδ]; linarith)
  have hK : C * (2 * (1 / L * L + max ζ (-delta κmax D)) ^ 2 + 2 * (Δ * β)) ≤ Δ * β := by
    rw [hmax, one_div, inv_mul_cancel₀ hL.ne']
    exact hCK
  have h := Lemmata.RiemannianGD.prox_criterion_aux hH (grad := gf)
    (one_div_nonneg.mpr hL.le) hC.le hΔ hβ hstat' (hlip (x N) hxN p hp) (hD (x N) hxN p hp)
    (fun h => absurd h (not_lt.mpr hκ)) hK hdist
  exact ⟨h.2 hC4, h.1⟩

end Lemmata.RiemannianMinMax
