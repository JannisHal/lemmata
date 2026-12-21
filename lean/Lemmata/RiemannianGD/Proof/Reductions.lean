module

public import Lemmata.RiemannianGD.Defs

@[expose] public section

/-!
# The Karcher mean and the reduction to strong convexity

The minimizer of the Karcher function of points of a geodesically convex set lies in the set,
under nonpositive curvature; the printed proof compares values only, which needs uniqueness
of the minimizer, supplied here by strong convexity. Adding `(ε / (2 R²)) d(x₀, ·)²` reduces
convex to strongly convex minimization: approximate minimizers of the sum are approximate
minimizers of the function, the minimizer of the sum is as close to `x₀` as any minimizer of
the function, and the constants of smoothness and strong convexity add.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Proposition 30.** Under the lower cosine inequality for some `κmax ≤ 0`, a minimizer of the
Karcher function of points of a geodesically convex set `X` lies in `X`, if it has a metric
projection onto `X`. -/
theorem karcher_mem {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {n : ℕ} (hn : 0 < n) (y : Fin n → M)
    (hy : ∀ i, y i ∈ X) {xs p : M} (hmin : ∀ z, karcher y xs ≤ karcher y z)
    (hp : IsProjection X xs p) : xs ∈ X := by
  have hn' : (0 : ℝ) < 2 * n := by positivity
  -- the projection does not increase the value
  have hle : ∑ i, dist p (y i) ^ 2 ≤ ∑ i, dist xs (y i) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg (dist_le_of_isProjection hU hL hκ hX hp (hy i)) 2
  -- strong convexity at the midpoint
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set m := geodesic xs p (1 / 2)
  have hmid : ∑ i, dist m (y i) ^ 2 ≤
      (∑ i, ((1 - 1 / 2) * dist xs (y i) ^ 2 + 1 / 2 * dist p (y i) ^ 2 -
        1 / 2 * (1 - 1 / 2) * dist xs p ^ 2)) :=
    Finset.sum_le_sum fun i _ => by
      have h := hL.sq_dist_geodesic_le hκ xs p (y i) ht
      rw [dist_comm (y i) m, dist_comm (y i) xs, dist_comm (y i) p] at h
      exact h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmid
  have hm := hmin m
  rw [karcher, karcher, div_le_div_iff_of_pos_right hn'] at hm
  have hd : (n : ℝ) * (1 / 2 * (1 - 1 / 2) * dist xs p ^ 2) ≤ 0 := by linarith
  have hd0 : dist xs p = 0 := by
    have : dist xs p ^ 2 ≤ 0 := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  rw [dist_eq_zero.mp hd0]
  exact hp.1

/-- **Remark 13, the reduction.** For `R > 0`, `ε ≥ 0` and
`F = f + (ε / (2 R²)) d(·, x₀)²`, a point `x̂` with `F(x̂) ≤ F(z) + ε / 2` for all `z` satisfies
`f(x̂) ≤ f(x) + ε` for every `x` with `d(x, x₀) ≤ R`. -/
theorem regularized_reduction {f : M → ℝ} {x₀ xh : M} {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hh : ∀ z, f xh + ε / (2 * R ^ 2) * dist xh x₀ ^ 2 ≤
      f z + ε / (2 * R ^ 2) * dist z x₀ ^ 2 + ε / 2)
    {x : M} (hx : dist x x₀ ≤ R) : f xh ≤ f x + ε := by
  have h1 := hh x
  have h2 : ε / (2 * R ^ 2) * dist x x₀ ^ 2 ≤ ε / 2 := by
    have : dist x x₀ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
    calc ε / (2 * R ^ 2) * dist x x₀ ^ 2 ≤ ε / (2 * R ^ 2) * R ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 2 := by field_simp
  have h3 : 0 ≤ ε / (2 * R ^ 2) * dist xh x₀ ^ 2 := by positivity
  linarith

/-- **Remark 13, the distance.** A minimizer of `F = f + (ε / (2 R²)) d(·, x₀)²`, `ε > 0`, is at
most as far from `x₀` as any minimizer of `f`. -/
theorem regularized_dist {f : M → ℝ} {x₀ xh xs : M} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hh : ∀ z, f xh + ε / (2 * R ^ 2) * dist xh x₀ ^ 2 ≤ f z + ε / (2 * R ^ 2) * dist z x₀ ^ 2)
    (hs : ∀ z, f xs ≤ f z) : dist xh x₀ ≤ dist xs x₀ := by
  have h1 := hh xs
  have h2 := hs xh
  have hc : 0 < ε / (2 * R ^ 2) := by positivity
  have h3 : dist xh x₀ ^ 2 ≤ dist xs x₀ ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hc]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h3

/-- **Remark 13, the constants.** On a set within distance `D` of `x₀` whose geodesics stay
within distance `D` of `x₀`, if `f` is `L`-smooth and `μ`-strongly convex, then
`F = f + (ε / R²) (d(·, x₀)² / 2)` is `(L + ζ_D ε / R²)`-smooth and
`(μ + δ_D ε / R²)`-strongly convex, with the gradient `∇f - (ε / R²) log_x x₀`. -/
theorem regularized_constants {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) {X : Set M} {f : M → ℝ} {gf : ∀ x, T x} {L μ D R ε : ℝ}
    {x₀ : M} (hε : 0 ≤ ε) (hR : 0 < R) (hXD : X ⊆ Metric.closedBall x₀ D)
    (hD : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist x₀ (geodesic x y t) ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) (hs : GSmoothOn X f gf L)
    (hc : StronglyGConvexOn X f gf μ) :
    GSmoothOn X (fun x => f x + ε / R ^ 2 * (dist x x₀ ^ 2 / 2))
        (fun x => gf x + (ε / R ^ 2) • -logMap x x₀) (L + ε / R ^ 2 * zeta κmin D) ∧
      StronglyGConvexOn X (fun x => f x + ε / R ^ 2 * (dist x x₀ ^ 2 / 2))
        (fun x => gf x + (ε / R ^ 2) • -logMap x x₀) (μ + ε / R ^ 2 * delta κmax D) := by
  have hc0 : 0 ≤ ε / R ^ 2 := by positivity
  exact ⟨hs.add (((hU.gSmoothOn_sqDist x₀ D).mono hXD).smul hc0),
    hc.add ((hL.stronglyGConvexOn_sqDist x₀ hD hπ).smul hc0)⟩

end Lemmata.RiemannianGD
