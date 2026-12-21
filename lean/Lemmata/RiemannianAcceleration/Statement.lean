module

public import Lemmata.RiemannianAcceleration.Defs
public import Lemmata.ConstantCurvature.Main

@[expose] public section

/-! # Statements for accelerated Riemannian proximal optimization -/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian Lemmata.ConstantCurvature
open scoped RealInnerProductSpace

universe u v

/-- **Proposition 3.** In an inexact Riemacon run on a geodesically convex set, the potential
satisfies `(1 - Δ_(k+1)) Ψ_(k+1) ≤ Ψ_k` for a minimizer `p` of the objective. The assumptions
on the geometry are the core's three comparison inequalities, with nonpositive upper curvature
bound. The penalty `ξ` can be larger than its value in the algorithm. -/
def RiemaconLyapunov : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (γ D ξ : ℝ) (p : M) (x q y : ℕ → M) (z : ∀ k, T (y k)),
      GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → 0 < γ → 0 ≤ D →
      riemaconPenalty κmin D ≤ ξ → StronglyGeodesicallyConvexOn X f 0 →
      p ∈ X → (∀ u ∈ X, f p ≤ f u) → IsRiemaconRun X f γ D ξ x q y z →
      ∀ k : ℕ, (1 - riemaconDelta (k + 1)) *
        riemaconPotential f γ ξ (k + 1) p (y (k + 1)) (z (k + 1)) ≤
          riemaconPotential f γ ξ k p (y k) (z k)

/-- **Theorem 4, convex case.** Feasible outputs have objective error at most
`1040 ξ² d(x₀,p)² / (γ k²)` after `k ≥ 1` rounds, without a smoothness hypothesis. -/
def RiemaconRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (γ D ξ : ℝ) (p : M) (x q y : ℕ → M) (z : ∀ k, T (y k)),
      GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → 0 < γ → 0 ≤ D →
      riemaconPenalty κmin D ≤ ξ → StronglyGeodesicallyConvexOn X f 0 →
      p ∈ X → (∀ u ∈ X, f p ≤ f u) → IsRiemaconRun X f γ D ξ x q y z →
      ∀ k : ℕ, 0 < k → y k ∈ X ∧
        f (y k) - f p ≤ 1040 * ξ ^ 2 * dist (x 0) p ^ 2 / (γ * (k : ℝ) ^ 2)

/-- **Theorem 4, strongly convex case.** Restart using blocks of length `m` satisfying
`γ μ m² ≥ 8320 ξ²`. Each block halves the distance to the minimizer and its final objective
gap is at most `μ/8` times the squared distance at the beginning of that block. -/
def RiemaconRestart : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (γ D ξ μ : ℝ) (p : M) (m : ℕ) (x q y : ℕ → ℕ → M)
      (z : ∀ j k, T (y j k)),
      GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → 0 < γ → 0 ≤ D →
      riemaconPenalty κmin D ≤ ξ → 0 < μ → StronglyGeodesicallyConvexOn X f μ →
      p ∈ X → (∀ u ∈ X, f p ≤ f u) → 0 < m → 8320 * ξ ^ 2 ≤ γ * μ * (m : ℝ) ^ 2 →
      IsRiemaconRestartRun X f γ D ξ m x q y z →
      ∀ j : ℕ, dist (x j 0) p ^ 2 ≤ (1 / 4) ^ j * dist (x 0 0) p ^ 2 ∧
        f (y j m) - f p ≤ (μ / 8) * (1 / 4) ^ j * dist (x 0 0) p ^ 2

/-- **Theorem 4 on hyperbolic space.** The rate with `ξ = 4 ζ(2D) - 3` for arbitrary
negative curvature and arbitrary real inner product dimension. No comparison hypothesis
remains. -/
def RiemaconHyperbolicRate : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : ℝ) [Fact (0 < s)] (X : Set (Scaled s (Hyperbolic V)))
    (f : Scaled s (Hyperbolic V) → ℝ) (γ D : ℝ) (p : Scaled s (Hyperbolic V))
    (x q y : ℕ → Scaled s (Hyperbolic V)) (z : ℕ → V),
    GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → 0 < γ → 0 ≤ D →
    StronglyGeodesicallyConvexOn X f 0 → p ∈ X → (∀ u ∈ X, f p ≤ f u) →
    let ξ := riemaconPenalty (-(1 / s ^ 2)) D
    IsRiemaconRun X f γ D ξ x q y z → ∀ k : ℕ, 0 < k → y k ∈ X ∧
      f (y k) - f p ≤ 1040 * ξ ^ 2 * dist (x 0) p ^ 2 / (γ * (k : ℝ) ^ 2)

/-- **Proposition 11 and Theorem 6's outer loop.** Every ball solve achieves `ε'` relative
to the exact minimum on its ball. If `ε' ≤ μ R² / (2 N²)`, all centers stay within `2R` of
`p`. If the initial objective error is at most `L R²/2`, the prescribed inner precision
and an explicit budget of `N` outer steps give `f(x_N) - f(p) ≤ ε`. The ball solves are
hypotheses; no gradient-oracle complexity for an implementation is asserted. -/
def BoostedRiemacon : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (f : M → ℝ) (μ R D ε' : ℝ) (p : M) (N : ℕ) (x q : ℕ → M),
      0 < μ → 0 < R → 0 < D → D ≤ 2 * R → 0 < N → 0 ≤ ε' →
      StronglyGeodesicallyConvexOn (Metric.closedBall p (3 * R)) f μ →
      (∀ v ∈ Metric.closedBall p (3 * R), f p ≤ f v) →
      dist (x 0) p ≤ R → ε' ≤ μ * R ^ 2 / (2 * (N : ℝ) ^ 2) →
      IsBallOptimizationRun f D ε' N x q →
      (∀ n ≤ N, dist (x n) p ≤ R + (n : ℝ) * (R / N) ∧
        f (x n) - f p ≤ (1 - D / (4 * R)) ^ n * (f (x 0) - f p) + (4 * R / D) * ε') ∧
      ∀ (L ε : ℝ), 0 < L → 0 < ε → f (x 0) - f p ≤ L * R ^ 2 / 2 →
        ε' ≤ D * ε / (8 * R) → Real.log (L * R ^ 2 / ε) ≤ (D / (4 * R)) * N →
        f (x N) - f p ≤ ε

/-! ### Gradient methods of the appendices -/

/-- **Proposition 14, the projection onto a ball.** For `0 ≤ r < d(x, y)`, the point
`γ_{xy}(r / d(x, y))` of the geodesic from `x` to `y` is a metric projection of `y` onto the
closed ball of radius `r` around `x`. -/
def BallProjection : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (x y : M) (r : ℝ), 0 ≤ r →
    r < dist x y → IsProjection (Metric.closedBall x r) y (geodesic x y (r / dist x y))

/-- **Proposition 15, one step of metric-projected gradient descent, with the corrected rate.**
Let the upper cosine inequality hold for `κmin` and the lower one for some `κmax ≤ 0`, let `X`
be geodesically convex, `ζ = ζ_D < 2` and `η = (2 - ζ)/L`. Let `x* ∈ X` with `d(x, x*) ≤ D`,
let `x̃` be the step `log_x x̃ = -η ∇f(x)` with `f(x*) ≤ f(x̃)`, the smoothness inequality from
`x` to `x̃` and the strong convexity inequality from `x` to `x*`, and let `x'` be a metric
projection of `x̃` onto `X`. Then `d(x', x*)² ≤ (1 - μ (2 - ζ) / L) d(x, x*)²`. -/
def ProjectedGradientStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ) (X : Set M)
    (f : M → ℝ) (g : ∀ x, T x) (L μ D : ℝ) (x xt x' xs : M), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 → GConvexSet X → 0 < L → Lemmata.Riemannian.zeta κmin D < 2 →
    xs ∈ X → dist x xs ≤ D → logMap x xt = -(((2 - Lemmata.Riemannian.zeta κmin D) / L) • g x) →
    f xs ≤ f xt → f xt ≤ f x + ⟪g x, logMap x xt⟫ + L / 2 * dist x xt ^ 2 →
    f x + ⟪g x, logMap x xs⟫ + μ / 2 * dist x xs ^ 2 ≤ f xs → IsProjection X xt x' →
      dist x' xs ^ 2 ≤ (1 - μ * (2 - Lemmata.Riemannian.zeta κmin D) / L) * dist x xs ^ 2

/-- **The rate printed in Proposition 15 is wrong.** On the real line, `f(x) = x² / 2` with the
gradient `x` is `1`-smooth and `1`-strongly convex, `ζ_2 = 1` in curvature `0`, and the ball
of radius `1` around the initial point `1` contains the minimizer `0`. The step with
`η = (2 - ζ_2)/1` goes from `1` to `0`, which is its own projection, while the printed factor
gives `d(x₁, x*)² ≤ (1 - 2 μ (2 - ζ)/L) d(x₀, x*)² = -1`. -/
def PrintedProjectedRateFails : Prop :=
  GSmoothOn Set.univ (fun x : ℝ => x ^ 2 / 2) (fun x => x) 1 ∧
  StronglyGConvexOn Set.univ (fun x : ℝ => x ^ 2 / 2) (fun x => x) 1 ∧
  Lemmata.Riemannian.zeta 0 2 = 1 ∧ (0 : ℝ) ∈ Metric.closedBall (1 : ℝ) (2 / 2) ∧
  logMap (1 : ℝ) 0 = -(((2 - Lemmata.Riemannian.zeta 0 2) / 1) • (1 : ℝ)) ∧
  IsProjection (Metric.closedBall (1 : ℝ) (2 / 2)) 0 0 ∧
  ¬(dist (0 : ℝ) 0 ^ 2 ≤ (1 - 2 * 1 * (2 - Lemmata.Riemannian.zeta 0 2) / 1) * dist (1 : ℝ) 0 ^ 2)

/-- **Theorem 16, gradient descent with the step `1 / L`.** If every step satisfies the
smoothness inequality, `f` is convex from each iterate towards `x*`, `f(x*)` is at most the
values of the iterates and `d(x_t, x*) ≤ R` for `t < N`, then
`f(x_N) - f(x*) ≤ 2 L R² / N`. -/
def GradientDescentSublinear : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (f : M → ℝ) (g : ∀ x, T x)
    (L R : ℝ) (xs : M) (x : ℕ → M) (N : ℕ), 0 < L → 0 ≤ R → 0 < N →
    (∀ t < N, logMap (x t) (x (t + 1)) = -((1 / L) • g (x t))) →
    (∀ t < N, f (x (t + 1)) ≤
      f (x t) + ⟪g (x t), logMap (x t) (x (t + 1))⟫ + L / 2 * dist (x t) (x (t + 1)) ^ 2) →
    (∀ t < N, f (x t) + ⟪g (x t), logMap (x t) xs⟫ ≤ f xs) → (∀ t ≤ N, f xs ≤ f (x t)) →
    (∀ t < N, dist (x t) xs ≤ R) → f (x N) - f xs ≤ 2 * L * R ^ 2 / N

/-- **Proposition 17, with the rate `1 - μ / L`.** Let `X` be geodesically convex and `f`
`L`-smooth and `μ`-strongly convex on `X`, `0 ≤ μ ≤ L`. If `x' ∈ X` minimizes the smoothness
model `⟪∇f(x), log_x y⟫ + (L/2) d(x, y)²` over `y ∈ X`, then
`f(x') - f(x*) ≤ (1 - μ / L) (f(x) - f(x*))` for every `x* ∈ X`. -/
def ModelStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f : M → ℝ)
    (g : ∀ x, T x) (L μ : ℝ) (x x' xs : M), GConvexSet X → 0 < L → 0 ≤ μ → μ ≤ L →
    GSmoothOn X f g L → StronglyGConvexOn X f g μ → x ∈ X → xs ∈ X →
    (x' ∈ X ∧ ∀ y ∈ X, ⟪g x, logMap x x'⟫ + L / 2 * dist x x' ^ 2 ≤
      ⟪g x, logMap x y⟫ + L / 2 * dist x y ^ 2) →
      f x' - f xs ≤ (1 - μ / L) * (f x - f xs)

/-- **Lemma 18, the warm start.** Let the upper cosine inequality hold for `κmin` and the lower
one for some `κmax ≤ 0`, let `X` be geodesically convex and `h` convex and `L'`-smooth on `X`.
Let `x'` be a metric projection of `x` onto `X`, `x⁺` the step `log_{x'} x⁺ = -∇h(x') / L'` and
`p₀` a metric projection of `x⁺` onto `X`. For every `p ∈ X`,
`h(p₀) - h(p) ≤ (ζ_{d(x', x⁺)} L' / 2) d(x', p)²` and `d(x', p) ≤ d(x, p)`. -/
def WarmStart : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ) (X : Set M)
    (h : M → ℝ) (gh : ∀ x, T x) (L' : ℝ) (x x' xp p₀ p : M), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 → GConvexSet X → 0 < L' → GSmoothOn X h gh L' →
    GConvexOn X h gh → IsProjection X x x' → logMap x' xp = -((1 / L') • gh x') →
    IsProjection X xp p₀ → p ∈ X →
      h p₀ - h p ≤ Lemmata.Riemannian.zeta κmin (dist x' xp) * L' / 2 * dist x' p ^ 2 ∧
        dist x' p ≤ dist x p

/-- **Remark 19, the warm start under star convexity and star smoothness.** In the setting of
the warm start, convexity and smoothness of `h` on `X` can be replaced by the two first-order
bounds at the projection `x'`: for every `p ∈ X`,
`h(x') + ⟪∇h(x'), log_{x'} p⟫ ≤ h(p) ≤ h(x') + ⟪∇h(x'), log_{x'} p⟫ + (L'/2) d(x', p)²`. -/
def StarWarmStart : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ) (X : Set M)
    (h : M → ℝ) (gh : ∀ x, T x) (L' : ℝ) (x x' xp p₀ p : M), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 → GConvexSet X → 0 < L' →
    (∀ q ∈ X, h q ≤ h x' + ⟪gh x', logMap x' q⟫ + L' / 2 * dist x' q ^ 2) →
    (∀ q ∈ X, h x' + ⟪gh x', logMap x' q⟫ ≤ h q) →
    IsProjection X x x' → logMap x' xp = -((1 / L') • gh x') →
    IsProjection X xp p₀ → p ∈ X →
      h p₀ - h p ≤ Lemmata.Riemannian.zeta κmin (dist x' xp) * L' / 2 * dist x' p ^ 2 ∧
        dist x' p ≤ dist x p

/-- **The printed Remark 19 fails.** With the projected point `x` in place of `x'` in the upper
bound, `d(x, p)²` instead of `d(x', p)²`, the warm start fails: on `X = [0, 1] ⊆ ℝ` with
`x = 2`, `x' = 1`, `h(p) = (p - 1) + (3/2)(p - 1)²`, `∇h(p) = 1 + 3(p - 1)` and `L' = 1`, both
printed bounds hold, the step and its projection give `p₀ = 0`, and
`h(p₀) - h(x') = 1/2 > C d(x', x')²` for every `C`. -/
def PrintedStarWarmStartFails : Prop :=
  (∀ p ∈ Set.Icc (0 : ℝ) 1, ((1 : ℝ) - 1 + 3 / 2 * (1 - 1) ^ 2) +
    ⟪(1 : ℝ) + 3 * (1 - 1), logMap (1 : ℝ) p⟫ ≤ (p - 1) + 3 / 2 * (p - 1) ^ 2) ∧
  (∀ p ∈ Set.Icc (0 : ℝ) 1, (p - 1) + 3 / 2 * (p - 1) ^ 2 ≤
    ((1 : ℝ) - 1 + 3 / 2 * (1 - 1) ^ 2) + ⟪(1 : ℝ) + 3 * (1 - 1), logMap (1 : ℝ) p⟫ +
      1 / 2 * dist (2 : ℝ) p ^ 2) ∧
  IsProjection (Set.Icc (0 : ℝ) 1) 2 1 ∧
  logMap (1 : ℝ) 0 = -((1 / 1 : ℝ) • ((1 : ℝ) + 3 * (1 - 1))) ∧
  IsProjection (Set.Icc (0 : ℝ) 1) 0 0 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
  ∀ C : ℝ, C * dist (1 : ℝ) 1 ^ 2 < ((0 : ℝ) - 1 + 3 / 2 * (0 - 1) ^ 2) -
    ((1 : ℝ) - 1 + 3 / 2 * (1 - 1) ^ 2)

/-- **The subroutine of Remark 20.** Under the hypotheses of the warm start, with `h` also
`μ'`-strongly convex on `X`, `0 ≤ μ' ≤ L'`, start at the warm start `p₀` and iterate the model
step of Proposition 17. For every `y* ∈ X`, after `n` steps
`h(pₙ) - h(y*) ≤ (1 - μ'/L')ⁿ (ζ_{d(x', x⁺)} L' / 2) d(x, y*)²`. -/
def SubroutineRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ) (X : Set M)
    (h : M → ℝ) (gh : ∀ x, T x) (L' μ' : ℝ) (x x' xp ys : M) (pk : ℕ → M),
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 → GConvexSet X → 0 < L' → 0 ≤ μ' →
    μ' ≤ L' → GSmoothOn X h gh L' → StronglyGConvexOn X h gh μ' → IsProjection X x x' →
    logMap x' xp = -((1 / L') • gh x') → ys ∈ X → IsProjection X xp (pk 0) →
    (∀ k, pk (k + 1) ∈ X ∧ ∀ y ∈ X, ⟪gh (pk k), logMap (pk k) (pk (k + 1))⟫ +
      L' / 2 * dist (pk k) (pk (k + 1)) ^ 2 ≤ ⟪gh (pk k), logMap (pk k) y⟫ +
        L' / 2 * dist (pk k) y ^ 2) →
    ∀ n : ℕ, h (pk n) - h ys ≤
      (1 - μ' / L') ^ n * (Lemmata.Riemannian.zeta κmin (dist x' xp) * L' / 2 * dist x ys ^ 2)

/-- **Remark 20 and Algorithm 3 for the proximal subproblem.** Let the upper cosine inequality
hold for `κmin` and the lower one for some `κmax ≤ 0`, let `X` be geodesically convex and
contained in the ball of radius `2D` around `x_k`, and let `f` be convex and `L`-smooth on `X`.
With `λ = ζ_{2D} / L` the subproblem is `h(y) = f(y) + d(y, x_k)² / (2λ)`. Run the warm start
and the model steps of Algorithm 3 with `L' = 2L`. For every `c > 0` and `y* ∈ X`, after
`n ≥ 2 ζ_{2D} log(ζ_{D'} L / c)` steps, where `D' = d(x', x⁺)`,
`h(pₙ) - h(y*) ≤ c d(x_k, y*)²`. -/
def ProxSubroutine : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ) (X : Set M)
    (f : M → ℝ) (gf : ∀ x, T x) (L D c : ℝ) (xk x' xp ys : M) (pk : ℕ → M) (n : ℕ),
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 → GConvexSet X → 0 < L → 0 < c →
    GSmoothOn X f gf L → StronglyGConvexOn X f gf 0 → X ⊆ Metric.closedBall xk (2 * D) →
    IsProjection X xk x' →
    logMap x' xp = -((1 / (2 * L)) •
      (gf x' + (L / Lemmata.Riemannian.zeta κmin (2 * D)) • -logMap x' xk)) →
    ys ∈ X → IsProjection X xp (pk 0) →
    (∀ k, pk (k + 1) ∈ X ∧ ∀ y ∈ X,
      ⟪gf (pk k) + (L / Lemmata.Riemannian.zeta κmin (2 * D)) • -logMap (pk k) xk,
          logMap (pk k) (pk (k + 1))⟫ + 2 * L / 2 * dist (pk k) (pk (k + 1)) ^ 2 ≤
        ⟪gf (pk k) + (L / Lemmata.Riemannian.zeta κmin (2 * D)) • -logMap (pk k) xk,
          logMap (pk k) y⟫ + 2 * L / 2 * dist (pk k) y ^ 2) →
    2 * Lemmata.Riemannian.zeta κmin (2 * D) *
        Real.log (Lemmata.Riemannian.zeta κmin (dist x' xp) * L / c) ≤ n →
      (f (pk n) + L / Lemmata.Riemannian.zeta κmin (2 * D) * (dist (pk n) xk ^ 2 / 2)) -
          (f ys + L / Lemmata.Riemannian.zeta κmin (2 * D) * (dist ys xk ^ 2 / 2)) ≤
        c * dist xk ys ^ 2

end Lemmata.RiemannianAcceleration
