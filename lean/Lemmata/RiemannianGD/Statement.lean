module

public import Lemmata.RiemannianGD.Defs
public import Lemmata.ConstantCurvature.Main
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Riemannian gradient descent: the results, as statements without proofs

The setting of all statements: a geodesic space `M` with the upper cosine inequality for a lower
curvature bound `κ`, a function `f` with a field `grad`, a point `xs`, and a run `x` of gradient
descent that starts at distance at most `R` from `xs`. Convexity and smoothness are assumed on a
closed ball around `xs` only, and the statements say that the run stays in this ball. Numbers of
theorems are those of the paper. One statement is about hyperbolic space itself, as constructed
in the entry on spaces of constant curvature; it has no geometric hypothesis.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open Lemmata.ConstantCurvature (Scaled Hyperbolic)
open scoped RealInnerProductSpace

universe u v u' v'

/-! ### Runs -/

/-- **Runs exist.** In a space with an exponential map, there is a run of gradient descent with
any step size from every starting point. -/
def RGDRunExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]
    (grad : ∀ x : M, T x) (η : ℝ) (x₀ : M), ∃ x : ℕ → M, x 0 = x₀ ∧ IsRGDRun grad η x

/-! ### One step -/

/-- **The inequality of one step.** For a step `logMap y y' = -σ • grad y` with `σ ≥ 0` between
two points of a ball around `xs` on which `f` is convex and `L`-smooth, and `λ ≥ 0` with
`ζ_ρ ≤ λ (2 - L σ)`:
`σ (λ (f(y') - f(xs)) - (λ - 1) (f(y) - f(xs))) ≤ (d(y, xs)² - d(y', xs)²) / 2`. -/
def StepInequality : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L ρ lam σ : ℝ) (xs y y' : M),
      GConvexOn (Metric.closedBall xs ρ) f grad → GSmoothOn (Metric.closedBall xs ρ) f grad L →
      y ∈ Metric.closedBall xs ρ → y' ∈ Metric.closedBall xs ρ → 0 ≤ σ →
      logMap y y' = -(σ • grad y) → 0 ≤ lam → zeta κ ρ ≤ lam * (2 - L * σ) →
      σ * (lam * (f y' - f xs) - (lam - 1) * (f y - f xs)) ≤
        (dist y xs ^ 2 - dist y' xs ^ 2) / 2

/-! ### The general statement -/

/-- **Gradient descent stays in a ball: the general statement.** Let `f` be convex and
`L`-smooth on the closed ball of radius `ρ` around `xs`, which `xs` minimizes `f` over. Let
`η ≥ 0`, `λ ≥ 1` and `ζ_ρ ≤ λ (2 - L η)`. If a run of gradient descent with step size `η`
starts in the ball with
`2 η (λ - 1) (f(x₀) - f(xs)) + d(x₀, xs)² < ρ²`, then for all `t`:
the point `x t` lies in the ball, `f(x (t + 1)) ≤ f(x t)`, and
`η (t + λ - 1) (f(x_t) - f(xs)) + d(x_t, xs)² / 2 ≤ η (λ - 1) (f(x₀) - f(xs)) + d(x₀, xs)² / 2`. -/
def RGDBounded : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L ρ lam η : ℝ) (xs : M) (x : ℕ → M),
      GConvexOn (Metric.closedBall xs ρ) f grad → GSmoothOn (Metric.closedBall xs ρ) f grad L →
      (∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) → 0 ≤ L → 0 ≤ η → 1 ≤ lam →
      zeta κ ρ ≤ lam * (2 - L * η) → IsRGDRun grad η x → x 0 ∈ Metric.closedBall xs ρ →
      2 * η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2 →
      ∀ t : ℕ, x t ∈ Metric.closedBall xs ρ ∧ f (x (t + 1)) ≤ f (x t) ∧
        η * (((t : ℝ) + lam - 1) * (f (x t) - f xs)) + dist (x t) xs ^ 2 / 2 ≤
          η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 / 2

/-- **The linear rate: the general statement.** In the setting of `RGDBounded`, if `f` is also
strongly convex with modulus `μ > 0` on the ball, then
`f(x_t) - f(xs) ≤ (1 - μ η (2 - L η))^t (f(x₀) - f(xs))`. -/
def RGDLinear : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L ρ lam η μ : ℝ) (xs : M) (x : ℕ → M),
      GConvexOn (Metric.closedBall xs ρ) f grad → GSmoothOn (Metric.closedBall xs ρ) f grad L →
      (∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) → 0 ≤ L → 0 ≤ η → 1 ≤ lam →
      zeta κ ρ ≤ lam * (2 - L * η) → IsRGDRun grad η x → x 0 ∈ Metric.closedBall xs ρ →
      2 * η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2 → 0 < μ →
      StronglyGConvexOn (Metric.closedBall xs ρ) f grad μ →
      ∀ t : ℕ, f (x t) - f xs ≤ (1 - μ * η * (2 - L * η)) ^ t * (f (x 0) - f xs)

/-- **Monotone distances.** In the setting of `RGDBounded` with `λ = 1`: if
`ζ_ρ ≤ 2 - L η` and `d(x₀, xs) < ρ`, then for all `t` the distance to `xs` does not increase,
`d(x (t + 1), xs) ≤ d(x t, xs)`, and `2 η t (f(x_t) - f(xs)) + d(x_t, xs)² ≤ d(x₀, xs)²`. For
`κ ≥ 0` the condition is `L η ≤ 1`. -/
def RGDFejer : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L ρ η : ℝ) (xs : M) (x : ℕ → M),
      GConvexOn (Metric.closedBall xs ρ) f grad → GSmoothOn (Metric.closedBall xs ρ) f grad L →
      (∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) → 0 ≤ L → 0 ≤ η →
      zeta κ ρ ≤ 2 - L * η → IsRGDRun grad η x → dist (x 0) xs < ρ →
      ∀ t : ℕ, dist (x (t + 1)) xs ≤ dist (x t) xs ∧
        2 * η * (t * (f (x t) - f xs)) + dist (x t) xs ^ 2 ≤ dist (x 0) xs ^ 2

/-! ### Step size `1 / L` -/

/-- **The constant of the radius `φ R ζ_R`.** For `R ≥ 0`,
`ζ_{φ R ζ_R} ≤ 1 + φ ζ_R² ≤ φ² ζ_R²`. -/
def ZetaGolden : Prop :=
  ∀ κ R : ℝ, 0 ≤ R →
    zeta κ (Real.goldenRatio * R * zeta κ R) ≤ 1 + Real.goldenRatio * zeta κ R ^ 2 ∧
      1 + Real.goldenRatio * zeta κ R ^ 2 ≤ Real.goldenRatio ^ 2 * zeta κ R ^ 2

/-- **Theorem 1.** Let `f` be convex and `L`-smooth on the closed ball of radius `φ R ζ_R`
around a point `xs` with `grad xs = 0`. The points of gradient descent with step size `1 / L`
from a point at distance at most `R` from `xs` stay in this ball. -/
def RGDIterates : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R : ℝ) (xs : M) (x : ℕ → M), 0 < L →
      GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad →
      GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L →
      grad xs = 0 → IsRGDRun grad (1 / L) x → dist (x 0) xs ≤ R →
      ∀ t : ℕ, dist (x t) xs ≤ Real.goldenRatio * R * zeta κ R

/-- **Proposition 2, the convex case.** In the setting of Theorem 1, with `ρ = φ R ζ_R`:
`t (f(x_t) - f(xs)) ≤ ζ_ρ L R² / 2`. -/
def RGDRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R : ℝ) (xs : M) (x : ℕ → M), 0 < L →
      GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad →
      GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L →
      grad xs = 0 → IsRGDRun grad (1 / L) x → dist (x 0) xs ≤ R →
      ∀ t : ℕ, (t : ℝ) * (f (x t) - f xs) ≤
        zeta κ (Real.goldenRatio * R * zeta κ R) * L * R ^ 2 / 2

/-- **Proposition 2, the number of steps.** In the setting of Theorem 1, for `ε > 0`:
`f(x_t) - f(xs) ≤ ε` for all `t ≥ φ² ζ_R² L R² / (2 ε)`. -/
def RGDComplexity : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R ε : ℝ) (xs : M) (x : ℕ → M), 0 < L → 0 < ε →
      GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad →
      GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L →
      grad xs = 0 → IsRGDRun grad (1 / L) x → dist (x 0) xs ≤ R →
      ∀ t : ℕ, Real.goldenRatio ^ 2 * zeta κ R ^ 2 * L * R ^ 2 / (2 * ε) ≤ t →
        f (x t) - f xs ≤ ε

/-- **Proposition 2, the strongly convex case.** In the setting of Theorem 1, if `f` is also
strongly convex with modulus `μ > 0` on the ball, then
`f(x_t) - f(xs) ≤ (1 - μ / L)^t (f(x₀) - f(xs))`. -/
def RGDStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R μ : ℝ) (xs : M) (x : ℕ → M), 0 < L → 0 < μ →
      GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad →
      GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L →
      StronglyGConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad μ →
      grad xs = 0 → IsRGDRun grad (1 / L) x → dist (x 0) xs ≤ R →
      ∀ t : ℕ, f (x t) - f xs ≤ (1 - μ / L) ^ t * (f (x 0) - f xs)

/-- **Proposition 2, the strongly convex case, number of steps.** In the same setting, for
`ε > 0`: `f(x_t) - f(xs) ≤ ε` for all `t ≥ (L / μ) log (L R² / (2 ε))`. -/
def RGDStronglyConvexComplexity : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R μ ε : ℝ) (xs : M) (x : ℕ → M), 0 < L → 0 < μ →
      0 < ε →
      GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad →
      GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L →
      StronglyGConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad μ →
      grad xs = 0 → IsRGDRun grad (1 / L) x → dist (x 0) xs ≤ R →
      ∀ t : ℕ, L / μ * Real.log (L * R ^ 2 / (2 * ε)) ≤ t → f (x t) - f xs ≤ ε

/-- **Theorem 1 and Proposition 2 with a bound on the initial gap.** Let `c > 1` and
`C c + 1 ≤ c²`. Let `f` be convex and `L`-smooth on the closed ball of radius `c R` around a
point `xs` with `grad xs = 0`, and let the starting point have distance at most `R` from `xs`
and gap `ζ_R (f(x₀) - f(xs)) ≤ C L R² / 2`. Then the points of gradient descent with step size
`1 / L` stay in this ball, and `t (f(x_t) - f(xs)) ≤ c² L R² / 2`. -/
def RGDInitialGap : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R c C : ℝ) (xs : M) (x : ℕ → M), 0 < L → 1 < c →
      C * c + 1 ≤ c ^ 2 →
      GConvexOn (Metric.closedBall xs (c * R)) f grad →
      GSmoothOn (Metric.closedBall xs (c * R)) f grad L →
      grad xs = 0 → IsRGDRun grad (1 / L) x → dist (x 0) xs ≤ R →
      zeta κ R * (f (x 0) - f xs) ≤ C * L * R ^ 2 / 2 →
      ∀ t : ℕ, dist (x t) xs ≤ c * R ∧ (t : ℝ) * (f (x t) - f xs) ≤ c ^ 2 * L * R ^ 2 / 2

/-- **The strongly convex case with a bound on the initial gap.** In the setting of
`RGDInitialGap`, if `f` is also strongly convex with modulus `μ > 0` on the ball of radius
`c R`, then `f(x_t) - f(xs) ≤ (1 - μ / L)^t (f(x₀) - f(xs))`. -/
def RGDInitialGapStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R c C μ : ℝ) (xs : M) (x : ℕ → M), 0 < L → 1 < c →
      C * c + 1 ≤ c ^ 2 → 0 < μ →
      GConvexOn (Metric.closedBall xs (c * R)) f grad →
      GSmoothOn (Metric.closedBall xs (c * R)) f grad L →
      StronglyGConvexOn (Metric.closedBall xs (c * R)) f grad μ →
      grad xs = 0 → IsRGDRun grad (1 / L) x → dist (x 0) xs ≤ R →
      zeta κ R * (f (x 0) - f xs) ≤ C * L * R ^ 2 / 2 →
      ∀ t : ℕ, f (x t) - f xs ≤ (1 - μ / L) ^ t * (f (x 0) - f xs)

/-- **Theorem 1 for hyperbolic space, with the bound of Criscitiello and Boumal as
hypothesis.** If the initial gap satisfies `ζ_R (f(x₀) - f(xs)) ≤ 4 L R²`, which is the bound
`f(x₀) - f(xs) ≤ (8 / ζ_R) L R² / 2` of Proposition 13 of Criscitiello and Boumal for hyperbolic
space, and `f` is convex and `L`-smooth on the closed ball of radius `(4 + √17) R` around a point
`xs` with `grad xs = 0`, then the points of gradient descent with step size `1 / L` stay in this
ball, and `t (f(x_t) - f(xs)) ≤ (4 + √17)² L R² / 2`. -/
def RGDHyperbolic : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R : ℝ) (xs : M) (x : ℕ → M), 0 < L →
      GConvexOn (Metric.closedBall xs ((4 + √17) * R)) f grad →
      GSmoothOn (Metric.closedBall xs ((4 + √17) * R)) f grad L →
      grad xs = 0 → IsRGDRun grad (1 / L) x → dist (x 0) xs ≤ R →
      zeta κ R * (f (x 0) - f xs) ≤ 4 * L * R ^ 2 →
      ∀ t : ℕ, dist (x t) xs ≤ (4 + √17) * R ∧
        (t : ℝ) * (f (x t) - f xs) ≤ (4 + √17) ^ 2 * L * R ^ 2 / 2

/-- **Theorem 1 and Proposition 2 in hyperbolic space.** Let `H` be the hyperbolic space over
`V` with the distances multiplied by `s`, a space of curvature `κ = -1 / s²`. Let `f` be convex
and `L`-smooth on the closed ball of radius `φ R ζ_R` around a point `xs` with `grad xs = 0`.
Then from every point `x₀` at distance at most `R` from `xs` there is a run of gradient descent
with step size `1 / L`; it stays in this ball, and `t (f(x_t) - f(xs)) ≤ ζ_ρ L R² / 2` with
`ρ = φ R ζ_R`. There is no hypothesis on the geometry. -/
def RGDHyperbolicSpace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : ℝ) [Fact (0 < s)]
    (f : Scaled s (Hyperbolic V) → ℝ) (grad : Scaled s (Hyperbolic V) → V) (L R : ℝ)
    (xs x₀ : Scaled s (Hyperbolic V)), 0 < L →
      GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta (-(1 / s ^ 2)) R)) f grad →
      GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta (-(1 / s ^ 2)) R)) f grad L →
      grad xs = 0 → dist x₀ xs ≤ R →
      ∃ x : ℕ → Scaled s (Hyperbolic V), x 0 = x₀ ∧ IsRGDRun grad (1 / L) x ∧
        ∀ t : ℕ, dist (x t) xs ≤ Real.goldenRatio * R * zeta (-(1 / s ^ 2)) R ∧
          (t : ℝ) * (f (x t) - f xs) ≤
            zeta (-(1 / s ^ 2)) (Real.goldenRatio * R * zeta (-(1 / s ^ 2)) R) * L * R ^ 2 / 2

/-! ### Step size `1 / (ζ L)` -/

/-- **Theorem 3.** Let `f` be convex and `L`-smooth on the closed ball of radius `√(3/2) R`
around a point `xs` with `grad xs = 0`, and let `ζ` be the constant at this radius. The points of
gradient descent with step size `1 / (ζ L)` from a point at distance at most `R` from `xs` stay
in this ball, and `t (f(x_t) - f(xs)) ≤ 3 ζ L R² / 4`. -/
def RGDZeta : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R : ℝ) (xs : M) (x : ℕ → M), 0 < L →
      GConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad →
      GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L →
      grad xs = 0 → IsRGDRun grad (1 / (zeta κ (√(3 / 2) * R) * L)) x → dist (x 0) xs ≤ R →
      ∀ t : ℕ, dist (x t) xs ≤ √(3 / 2) * R ∧
        (t : ℝ) * (f (x t) - f xs) ≤ 3 * zeta κ (√(3 / 2) * R) * L * R ^ 2 / 4

/-- **Theorem 3, the strongly convex case.** In the same setting, if `f` is also strongly convex
with modulus `μ > 0` on the ball, then
`f(x_t) - f(xs) ≤ (1 - μ / (ζ L))^t (f(x₀) - f(xs))`. -/
def RGDZetaStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R μ : ℝ) (xs : M) (x : ℕ → M), 0 < L → 0 < μ →
      GConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad →
      GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L →
      StronglyGConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad μ →
      grad xs = 0 → IsRGDRun grad (1 / (zeta κ (√(3 / 2) * R) * L)) x → dist (x 0) xs ≤ R →
      ∀ t : ℕ, f (x t) - f xs ≤
        (1 - μ / (zeta κ (√(3 / 2) * R) * L)) ^ t * (f (x 0) - f xs)

/-- **Theorem 3, the numbers of steps.** In the setting of Theorem 3, for `ε > 0` and `ζ` the
constant at the radius `√(3/2) R`: `f(x_t) - f(xs) ≤ ε` for all `t ≥ 3 ζ L R² / (4 ε)`; and if
`f` is also strongly convex with modulus `μ > 0` on the ball, for all
`t ≥ (ζ L / μ) log (L R² / (2 ε))`. -/
def RGDZetaComplexity : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (L R ε : ℝ) (xs : M) (x : ℕ → M), 0 < L → 0 < ε →
      GConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad →
      GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L →
      grad xs = 0 → IsRGDRun grad (1 / (zeta κ (√(3 / 2) * R) * L)) x → dist (x 0) xs ≤ R →
      ∀ t : ℕ,
        (3 * zeta κ (√(3 / 2) * R) * L * R ^ 2 / (4 * ε) ≤ t → f (x t) - f xs ≤ ε) ∧
        ∀ μ : ℝ, 0 < μ → StronglyGConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad μ →
          zeta κ (√(3 / 2) * R) * L / μ * Real.log (L * R ^ 2 / (2 * ε)) ≤ t →
          f (x t) - f xs ≤ ε

/-! ### The subgradient method -/

/-- **Theorem 4, the general statement.** Let `f` be convex on the closed ball of radius `√2 R`
around `xs` with a field of subgradients of norm at most `G` there, let `xs` minimize `f` over
this ball, and let the ball be geodesically convex. Let `η ≥ 0`, `N ≥ 1` and
`ζ N (η G)² ≤ R²`, with `ζ` the constant at the radius `√2 R`. If the first `N` steps of `x` are
subgradient steps with step size `η` and `d(x₀, xs) ≤ R`, then the points `x 0, …, x N` lie in
the ball, and the uniform geodesic average `x̄` of `x 0, …, x (N - 1)` satisfies
`2 η N (f(x̄) - f(xs)) ≤ R² + ζ N (η G)²`. -/
def SubgradientMethod : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (G R η : ℝ) (xs : M) (x : ℕ → M) (N : ℕ),
      GConvexSet (Metric.closedBall xs (√2 * R)) →
      GConvexOn (Metric.closedBall xs (√2 * R)) f grad →
      (∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y) →
      (∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) → 0 ≤ η → 0 < N →
      (∀ t < N, logMap (x t) (x (t + 1)) = -(η • grad (x t))) → dist (x 0) xs ≤ R →
      zeta κ (√2 * R) * N * (η * G) ^ 2 ≤ R ^ 2 →
      (∀ t ≤ N, dist (x t) xs ≤ √2 * R) ∧
        2 * η * N * (f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs) ≤
          R ^ 2 + zeta κ (√2 * R) * N * (η * G) ^ 2

/-- **Theorem 4.** In the same setting with `G, R > 0` and the step size
`η = R / (G √(ζ N))`: the points `x 0, …, x N` lie in the ball of radius `√2 R`, and the uniform
geodesic average of `x 0, …, x (N - 1)` satisfies `f(x̄) - f(xs) ≤ √ζ G R / √N`. -/
def SubgradientRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (G R : ℝ) (xs : M) (x : ℕ → M) (N : ℕ),
      GConvexSet (Metric.closedBall xs (√2 * R)) →
      GConvexOn (Metric.closedBall xs (√2 * R)) f grad →
      (∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y) →
      (∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) → 0 < G → 0 < R → 0 < N →
      (∀ t < N, logMap (x t) (x (t + 1)) =
        -((R / (G * √(zeta κ (√2 * R) * N))) • grad (x t))) →
      dist (x 0) xs ≤ R →
      (∀ t ≤ N, dist (x t) xs ≤ √2 * R) ∧
        f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs ≤
          √(zeta κ (√2 * R)) * G * R / √N

/-- **Theorem 4, the number of steps.** In the setting of `SubgradientRate`, for `ε > 0`: if
`N ≥ ζ G² R² / ε²`, then `f(x̄) - f(xs) ≤ ε`. -/
def SubgradientComplexity : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (f : M → ℝ) (grad : ∀ x, T x) (G R ε : ℝ) (xs : M) (x : ℕ → M) (N : ℕ),
      GConvexSet (Metric.closedBall xs (√2 * R)) →
      GConvexOn (Metric.closedBall xs (√2 * R)) f grad →
      (∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y) →
      (∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) → 0 < G → 0 < R → 0 < N → 0 < ε →
      (∀ t < N, logMap (x t) (x (t + 1)) =
        -((R / (G * √(zeta κ (√2 * R) * N))) • grad (x t))) →
      dist (x 0) xs ≤ R → zeta κ (√2 * R) * G ^ 2 * R ^ 2 / ε ^ 2 ≤ N →
      f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs ≤ ε

/-! ### The proximal point method -/

/-- **Proposition 6.** Let `f` be geodesically convex on the geodesically convex set `X`, let
`zs` minimize `f` over `X`, and let `z (t + 1)` be a proximal point of `z t` for all `t`. If
`d(z 0, zs) ≤ R`, with `2 R √κmax < π` if `κmax > 0`, and `δ_{2R} ≥ 0`, then
`d(z (t + 1), zs) ≤ d(z t, zs) ≤ R` for all `t`. -/
def RPPAMonotone : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax →
    ∀ (X : Set M) (f : M → ℝ) (zs : M) (η R : ℝ) (z : ℕ → M), GConvexSet X →
      GeodesicallyConvexOn X f → zs ∈ X → (∀ y ∈ X, f zs ≤ f y) → 0 < η →
      (∀ t, IsProximalPoint X f η (z t) (z (t + 1))) → dist (z 0) zs ≤ R →
      (0 < κmax → 2 * R * √κmax < Real.pi) → 0 ≤ delta κmax (2 * R) →
      ∀ t : ℕ, dist (z (t + 1)) zs ≤ dist (z t) zs ∧ dist (z t) zs ≤ R

/-- **The rate of the exact proximal point method.** In the situation of Proposition 6, with
`z 0 ∈ X` and `f` strongly geodesically convex with modulus `μ ≥ 0` on `X`: for all `t`,
`2 η (f(z (t + 1)) - f(zs)) + (1 + η μ) d(z (t + 1), zs)² ≤ d(z t, zs)²` and
`2 η t (f(z t) - f(zs)) + d(z t, zs)² ≤ d(z 0, zs)²`. -/
def RPPARate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax →
    ∀ (X : Set M) (f : M → ℝ) (zs : M) (η μ R : ℝ) (z : ℕ → M), GConvexSet X →
      StronglyGeodesicallyConvexOn X f μ → 0 ≤ μ → zs ∈ X → (∀ y ∈ X, f zs ≤ f y) → 0 < η →
      (∀ t, IsProximalPoint X f η (z t) (z (t + 1))) → z 0 ∈ X → dist (z 0) zs ≤ R →
      (0 < κmax → 2 * R * √κmax < Real.pi) → 0 ≤ delta κmax (2 * R) →
      ∀ t : ℕ,
        2 * η * (f (z (t + 1)) - f zs) + (1 + η * μ) * dist (z (t + 1)) zs ^ 2 ≤
          dist (z t) zs ^ 2 ∧
        2 * η * (t * (f (z t) - f zs)) + dist (z t) zs ^ 2 ≤ dist (z 0) zs ^ 2

/-- **An inexact proximal step.** Let `D` bound the distances from `zs` along the geodesic from
the new point `z'` to `z`, with `D √κ < π` if `κ > 0`, let `0 ≤ β ≤ δ_D` and `Δ ≥ 0`, and let
a vector `w` at `z'` satisfy `‖η • w - logMap z' z‖² ≤ Δ β d(z', z)²`. Then
`2 η ⟪-w, logMap z' zs⟫ ≤ d(z, zs)² - (1 - Δ) d(z', zs)²`. -/
def ProxStepInexact : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ →
    ∀ (z z' zs : M) (w : T z') (η Δ β D : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, dist zs (geodesic z' z s) ≤ D) →
      (0 < κ → D * √κ < Real.pi) → 0 ≤ β → β ≤ delta κ D → 0 ≤ Δ →
      ‖η • w - logMap z' z‖ ^ 2 ≤ Δ * β * dist z' z ^ 2 →
      2 * η * ⟪-w, logMap z' zs⟫ ≤ dist z zs ^ 2 - (1 - Δ) * dist z' zs ^ 2

/-- **Theorem 7 for a variational inequality, convex case.** Let `zs` be a point with
`d(z 0, zs) ≤ R`, with `5 R √κ < π` if `κ > 0`, and `δ_{5R} ≥ 0`. Let the points `p t` satisfy
`d(p t, z t) ≤ d(zs, z t)` and `⟪logMap (p t) (z t), logMap (p t) zs⟫ ≤ 0`, as the exact
proximal points do. Let the new points satisfy the two criteria of the method,
`d(z (t + 1), p t) ≤ d(z t, p t) / 2` and
`‖η • w t - logMap (z (t + 1)) (z t)‖² ≤ (t + 2)⁻² δ_{5R} d(z (t + 1), z t)²`, and let
`0 ≤ g t ≤ ⟪-w t, logMap (z (t + 1)) zs⟫` whenever `d(z (t + 1), zs) ≤ 5 R`. Then for all `t`:
`d(z t, zs)² ≤ 2 R²` and `2 η (g 0 + … + g (t - 1)) + d(z t, zs)² ≤ 3 R²`. -/
def RIPPAVariational : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ →
    ∀ (zs : M) (η R : ℝ) (z p : ℕ → M) (w : ∀ t, T (z (t + 1))) (g : ℕ → ℝ), 0 ≤ η → 0 ≤ R →
      (0 < κ → 5 * R * √κ < Real.pi) → 0 ≤ delta κ (5 * R) → dist (z 0) zs ≤ R →
      (∀ t, dist (p t) (z t) ≤ dist zs (z t)) →
      (∀ t, ⟪logMap (p t) (z t), logMap (p t) zs⟫ ≤ 0) →
      (∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2) →
      (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
        (((t : ℝ) + 2) ^ 2)⁻¹ * delta κ (5 * R) * dist (z (t + 1)) (z t) ^ 2) →
      (∀ t, dist (z (t + 1)) zs ≤ 5 * R →
        0 ≤ g t ∧ g t ≤ ⟪-w t, logMap (z (t + 1)) zs⟫) →
      ∀ t : ℕ, dist (z t) zs ^ 2 ≤ 2 * R ^ 2 ∧
        2 * η * ∑ i ∈ Finset.range t, g i + dist (z t) zs ^ 2 ≤ 3 * R ^ 2

/-- **Theorem 7 for a variational inequality, strongly convex case.** As in the convex case,
with `μ ≥ 0`, the tolerance `η μ / 2` in place of `(t + 2)⁻²`, and
`0 ≤ g t` and `g t + (μ/2) d(z (t + 1), zs)² ≤ ⟪-w t, logMap (z (t + 1)) zs⟫`. Then for all
`t`: `2 η g t + (1 + η μ / 2) d(z (t + 1), zs)² ≤ d(z t, zs)²` and
`d(z t, zs)² ≤ d(z 0, zs)² / (1 + η μ / 2)^t`. -/
def RIPPAVariationalStrongly : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ →
    ∀ (zs : M) (η μ R : ℝ) (z p : ℕ → M) (w : ∀ t, T (z (t + 1))) (g : ℕ → ℝ), 0 ≤ η →
      0 ≤ μ → 0 ≤ R → (0 < κ → 5 * R * √κ < Real.pi) → 0 ≤ delta κ (5 * R) →
      dist (z 0) zs ≤ R → (∀ t, dist (p t) (z t) ≤ dist zs (z t)) →
      (∀ t, ⟪logMap (p t) (z t), logMap (p t) zs⟫ ≤ 0) →
      (∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2) →
      (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
        η * μ / 2 * delta κ (5 * R) * dist (z (t + 1)) (z t) ^ 2) →
      (∀ t, dist (z (t + 1)) zs ≤ 5 * R → 0 ≤ g t ∧
        g t + μ / 2 * dist (z (t + 1)) zs ^ 2 ≤ ⟪-w t, logMap (z (t + 1)) zs⟫) →
      ∀ t : ℕ, 2 * η * g t + (1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2 ∧
        dist (z t) zs ^ 2 ≤ dist (z 0) zs ^ 2 / (1 + η * μ / 2) ^ t

/-- **Theorem 7 for a variational inequality and `κ ≤ 0`.** For an upper curvature bound
`κ ≤ 0`, the conclusions of the two cases hold without the points `p t` and the first
criterion, and with the second criterion in the form
`‖η • w t - logMap (z (t + 1)) (z t)‖² ≤ Δ d(z (t + 1), z t)²`, `Δ = (t + 2)⁻²` or
`Δ = η μ / 2`. -/
def RIPPAVariationalNonpos : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ (zs : M) (η μ R : ℝ) (z : ℕ → M) (w : ∀ t, T (z (t + 1))) (g : ℕ → ℝ), 0 ≤ η →
      dist (z 0) zs ≤ R →
      ((∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
          (((t : ℝ) + 2) ^ 2)⁻¹ * dist (z (t + 1)) (z t) ^ 2) →
        (∀ t, 0 ≤ g t ∧ g t ≤ ⟪-w t, logMap (z (t + 1)) zs⟫) →
        ∀ t : ℕ, dist (z t) zs ^ 2 ≤ 2 * R ^ 2 ∧
          2 * η * ∑ i ∈ Finset.range t, g i + dist (z t) zs ^ 2 ≤ 3 * R ^ 2) ∧
      (0 ≤ μ →
        (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
          η * μ / 2 * dist (z (t + 1)) (z t) ^ 2) →
        (∀ t, 0 ≤ g t ∧
          g t + μ / 2 * dist (z (t + 1)) zs ^ 2 ≤ ⟪-w t, logMap (z (t + 1)) zs⟫) →
        ∀ t : ℕ,
          2 * η * g t + (1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2 ∧
          dist (z t) zs ^ 2 ≤ dist (z 0) zs ^ 2 / (1 + η * μ / 2) ^ t)

/-- **A bound against any comparator, for `κ ≤ 0`.** Let the second criterion hold with the
tolerance `(t + 2)⁻²`, let `c` be any point, and let `h t ≤ ⟪-w t, logMap (z (t + 1)) c⟫`; the
numbers `h t` may be negative. If `B` bounds the distances `d(z t, c)`, then for all `t`:
`2 η (h 0 + … + h (t - 1)) + d(z t, c)² ≤ d(z 0, c)² + B²`. -/
def RIPPAComparator : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ (c : M) (η B : ℝ) (z : ℕ → M) (w : ∀ t, T (z (t + 1))) (h : ℕ → ℝ), 0 ≤ η →
      (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
        (((t : ℝ) + 2) ^ 2)⁻¹ * dist (z (t + 1)) (z t) ^ 2) →
      (∀ t, h t ≤ ⟪-w t, logMap (z (t + 1)) c⟫) → (∀ t, dist (z t) c ≤ B) →
      ∀ t : ℕ, 2 * η * ∑ i ∈ Finset.range t, h i + dist (z t) c ^ 2 ≤ dist (z 0) c ^ 2 + B ^ 2

/-- **Theorem 7 for minimization, convex case.** Let `X` be a geodesically convex set that
contains the closed ball of radius `5 R` around `zs`, let `f` be geodesically convex on `X`
with minimizer `zs`, and let `d(z 0, zs) ≤ R`, with `5 R √κmax < π` if `κmax > 0`, and
`δ_{5R} ≥ 0`. Let `p t` be a proximal point of `z t`, let `w t` be a subgradient of `f` at
`z (t + 1)`, and let the two criteria hold with the tolerance `(t + 2)⁻²`. Then for all `t`:
`d(z t, zs)² ≤ 2 R²`,
`2 η ((f(z 1) - f(zs)) + … + (f(z t) - f(zs))) + d(z t, zs)² ≤ 3 R²`, and for `N ≥ 1` the
uniform geodesic average `z̄` of `z 1, …, z N` satisfies `2 η N (f(z̄) - f(zs)) ≤ 3 R²`. -/
def RIPPAConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax →
    ∀ (X : Set M) (f : M → ℝ) (zs : M) (η R : ℝ) (z p : ℕ → M) (w : ∀ t, T (z (t + 1))),
      GConvexSet X → Metric.closedBall zs (5 * R) ⊆ X → GeodesicallyConvexOn X f →
      (∀ y ∈ X, f zs ≤ f y) → 0 < η → 0 ≤ R → (0 < κmax → 5 * R * √κmax < Real.pi) →
      0 ≤ delta κmax (5 * R) → dist (z 0) zs ≤ R →
      (∀ t, IsProximalPoint X f η (z t) (p t)) →
      (∀ t, IsSubgradientOn X f 0 (z (t + 1)) (w t)) →
      (∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2) →
      (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
        (((t : ℝ) + 2) ^ 2)⁻¹ * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) →
      (∀ t : ℕ, dist (z t) zs ^ 2 ≤ 2 * R ^ 2 ∧
        2 * η * ∑ i ∈ Finset.range t, (f (z (i + 1)) - f zs) + dist (z t) zs ^ 2 ≤
          3 * R ^ 2) ∧
      ∀ N : ℕ, 0 < N →
        2 * η * N * (f (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (N - 1)) - f zs) ≤
          3 * R ^ 2

/-- **Theorem 7 for minimization, strongly convex case.** In the same situation, with vectors
`w t` that are subgradients of modulus `μ ≥ 0` at `z (t + 1)` on the ball of radius `√2 R`
around `zs`, and the tolerance `η μ / 2`: for all `t`,
`(1 + η μ / 2) d(z (t + 1), zs)² ≤ d(z t, zs)²` and `d(z t, zs)² ≤ R² / (1 + η μ / 2)^t`; and
for `μ > 0`, `R > 0` and `ε > 0`, `d(z t, zs)² ≤ ε` for all
`t ≥ (1 + 2 / (η μ)) log (R² / ε)`. -/
def RIPPAStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax →
    ∀ (X : Set M) (f : M → ℝ) (zs : M) (η μ R : ℝ) (z p : ℕ → M) (w : ∀ t, T (z (t + 1))),
      GConvexSet X → Metric.closedBall zs (5 * R) ⊆ X → GeodesicallyConvexOn X f →
      (∀ y ∈ X, f zs ≤ f y) → 0 < η → 0 ≤ R → 0 ≤ μ →
      (0 < κmax → 5 * R * √κmax < Real.pi) → 0 ≤ delta κmax (5 * R) → dist (z 0) zs ≤ R →
      (∀ t, IsProximalPoint X f η (z t) (p t)) →
      (∀ t, IsSubgradientOn (Metric.closedBall zs (√2 * R)) f μ (z (t + 1)) (w t)) →
      (∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2) →
      (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
        η * μ / 2 * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) →
      ∀ t : ℕ, ((1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2 ∧
          dist (z t) zs ^ 2 ≤ R ^ 2 / (1 + η * μ / 2) ^ t) ∧
        (0 < μ → 0 < R → ∀ ε : ℝ, 0 < ε →
          (1 + 2 / (η * μ)) * Real.log (R ^ 2 / ε) ≤ t → dist (z t) zs ^ 2 ≤ ε)

/-! ### The proximal point method for saddle point problems -/

/-- **Proposition 6 for saddle point problems.** Let both factors satisfy an upper cosine
inequality and the lower cosine inequality for `κmax`. Let `f` be convex-concave on the product
of the geodesically convex sets `X` and `Y`, let `zs` be a saddle point of `f` on `X × Y`, and
let `z (t + 1)` be a saddle proximal point of `z t` for all `t`. If `d(z 0, zs) ≤ R`, with
`2 R √κmax < π` if `κmax > 0`, and `δ_{2R} ≥ 0`, then `d(z (t + 1), zs) ≤ d(z t, zs) ≤ R` for
all `t`. -/
def RPPASaddle : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κ κ' κmax : ℝ), CosineUpper M κ → CosineUpper N κ' → CosineLower M κmax →
    CosineLower N κmax →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (zs : GProd M N) (η R : ℝ) (z : ℕ → GProd M N),
      GConvexSet X → GConvexSet Y → ConvexConcaveOn X Y f →
      IsSaddlePointOn X Y f zs.fst zs.snd → 0 < η →
      (∀ t, IsSaddleProximalPoint X Y f η (z t) (z (t + 1))) → dist (z 0) zs ≤ R →
      (0 < κmax → 2 * R * √κmax < Real.pi) → 0 ≤ delta κmax (2 * R) →
      ∀ t : ℕ, dist (z (t + 1)) zs ≤ dist (z t) zs ∧ dist (z t) zs ≤ R

/-- **Theorem 7 for saddle point problems, convex-concave case.** Let `X` and `Y` be
geodesically convex sets whose product contains the closed ball of radius `5 R` around the
saddle point `zs` of the convex-concave function `f`, and let `d(z 0, zs) ≤ R`, with
`5 R √κmax < π` if `κmax > 0`, and `δ_{5R} ≥ 0`. Let `p t` be a saddle proximal point of `z t`,
let `w t` be a saddle subgradient at `z (t + 1)`, and let the two criteria of the method hold
with the tolerance `(t + 2)⁻²`. Then for all `t`: `d(z t, zs)² ≤ 2 R²` and
`2 η Σ_{i=1}^{t} (f(x_i, ys) - f(xs, y_i)) + d(z t, zs)² ≤ 3 R²`; and for `n ≥ 1` the uniform
geodesic average `(x̄, ȳ)` of `z 1, …, z n` satisfies `2 η n (f(x̄, ys) - f(xs, ȳ)) ≤ 3 R²`. -/
def RIPPASaddle : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κ κ' κmax : ℝ), CosineUpper M κ → CosineUpper N κ' → CosineLower M κmax →
    CosineLower N κmax →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (zs : GProd M N) (η R : ℝ)
      (z p : ℕ → GProd M N) (w : ∀ t, ProdTangent T S (z (t + 1))),
      GConvexSet X → GConvexSet Y → Metric.closedBall zs (5 * R) ⊆ prodSet X Y →
      ConvexConcaveOn X Y f → IsSaddlePointOn X Y f zs.fst zs.snd → 0 < η → 0 ≤ R →
      (0 < κmax → 5 * R * √κmax < Real.pi) → 0 ≤ delta κmax (5 * R) → dist (z 0) zs ≤ R →
      (∀ t, IsSaddleProximalPoint X Y f η (z t) (p t)) →
      (∀ t, IsSaddleSubgradientOn X Y f 0 (z (t + 1)) (w t)) →
      (∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2) →
      (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
        (((t : ℝ) + 2) ^ 2)⁻¹ * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) →
      (∀ t : ℕ, dist (z t) zs ^ 2 ≤ 2 * R ^ 2 ∧
        2 * η * ∑ i ∈ Finset.range t,
            (f (z (i + 1)).fst zs.snd - f zs.fst (z (i + 1)).snd) +
          dist (z t) zs ^ 2 ≤ 3 * R ^ 2) ∧
      ∀ n : ℕ, 0 < n →
        2 * η * n *
            (f (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (n - 1)).fst zs.snd -
              f zs.fst (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (n - 1)).snd) ≤
          3 * R ^ 2

/-- **Theorem 7 for saddle point problems, strongly convex-concave case.** In the same
situation, let `w t` be saddle subgradients with modulus `μ ≥ 0` on sets `X'`, `Y'` that contain
the components of the saddle point, and let the second criterion hold with the tolerance
`η μ / 2`. Then for all `t`: `(1 + η μ / 2) d(z (t + 1), zs)² ≤ d(z t, zs)²` and
`d(z t, zs)² ≤ R² / (1 + η μ / 2)^t`; and for `μ > 0`, `R > 0`, `ε > 0`,
`d(z t, zs)² ≤ ε` for all `t ≥ (1 + 2 / (η μ)) log (R² / ε)`. -/
def RIPPASaddleStrongly : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κ κ' κmax : ℝ), CosineUpper M κ → CosineUpper N κ' → CosineLower M κmax →
    CosineLower N κmax →
    ∀ (X X' : Set M) (Y Y' : Set N) (f : M → N → ℝ) (zs : GProd M N) (η μ R : ℝ)
      (z p : ℕ → GProd M N) (w : ∀ t, ProdTangent T S (z (t + 1))),
      GConvexSet X → GConvexSet Y → Metric.closedBall zs (5 * R) ⊆ prodSet X Y →
      ConvexConcaveOn X Y f → IsSaddlePointOn X Y f zs.fst zs.snd → 0 < η → 0 ≤ R → 0 ≤ μ →
      (0 < κmax → 5 * R * √κmax < Real.pi) → 0 ≤ delta κmax (5 * R) → dist (z 0) zs ≤ R →
      (∀ t, IsSaddleProximalPoint X Y f η (z t) (p t)) → zs ∈ prodSet X' Y' →
      (∀ t, IsSaddleSubgradientOn X' Y' f μ (z (t + 1)) (w t)) →
      (∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2) →
      (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
        η * μ / 2 * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) →
      ∀ t : ℕ, ((1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2 ∧
          dist (z t) zs ^ 2 ≤ R ^ 2 / (1 + η * μ / 2) ^ t) ∧
        (0 < μ → 0 < R → ∀ ε : ℝ, 0 < ε →
          (1 + 2 / (η * μ)) * Real.log (R ^ 2 / ε) ≤ t → dist (z t) zs ^ 2 ≤ ε)

/-- **An `ε`-saddle point, for `κmax ≤ 0`.** Let both factors satisfy the lower cosine
inequality for some `κmax ≤ 0`. Let `f` be convex-concave on the product of the geodesically
convex sets `X` and `Y`, with a saddle point `zs` and `d(z 0, zs) ≤ R`, and let every point of
`X × Y` have distance at most `ρ` from `zs`. Let the points `z (t + 1)` lie in `X × Y`, with
saddle subgradients `w t`, and let
`‖η • w t - logMap (z (t + 1)) (z t)‖² ≤ (t + 2)⁻² d(z (t + 1), z t)²`. Then for `n ≥ 1` the
uniform geodesic average of `z 1, …, z n` is an `ε`-saddle point of `f` on `X × Y` for
`ε = ((R + ρ)² + (√2 R + ρ)²) / (2 η n)`. -/
def RIPPASaddleApprox : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmax : ℝ), CosineLower M κmax → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (zs : GProd M N) (η R ρ : ℝ)
      (z : ℕ → GProd M N) (w : ∀ t, ProdTangent T S (z (t + 1))),
      GConvexSet X → GConvexSet Y → ConvexConcaveOn X Y f →
      IsSaddlePointOn X Y f zs.fst zs.snd → 0 < η → 0 ≤ R → dist (z 0) zs ≤ R →
      (∀ t, z (t + 1) ∈ prodSet X Y) →
      (∀ t, IsSaddleSubgradientOn X Y f 0 (z (t + 1)) (w t)) →
      (∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
        (((t : ℝ) + 2) ^ 2)⁻¹ * dist (z (t + 1)) (z t) ^ 2) →
      (∀ c ∈ prodSet X Y, dist c zs ≤ ρ) →
      ∀ n : ℕ, 0 < n →
        IsApproxSaddlePointOn X Y f (((R + ρ) ^ 2 + (√2 * R + ρ) ^ 2) / (2 * η * n))
          (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (n - 1)).fst
          (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (n - 1)).snd

/-! ### The Moreau envelope -/

/-- **The value of the Moreau envelope.** If `p` is a proximal point of `x`, the Moreau envelope
at `x` is `f(p) + d(p, x)² / (2η)`. -/
def MoreauValue : Prop :=
  ∀ {M : Type u} [MetricSpace M] (X : Set M) (f : M → ℝ) (η : ℝ) (x p : M),
    IsProximalPoint X f η x p → moreauEnvelope X f η x = f p + dist p x ^ 2 / (2 * η)

/-- **Theorem 11.** Under the upper cosine inequality, let `p` be a proximal point of `x` and
`q` a proximal point of `y`. Then the Moreau envelope `M` satisfies
`M(y) ≤ M(x) + ⟪-η⁻¹ • logMap x p, logMap x y⟫ + (ζ_{d(x, p)} / (2η)) d(x, y)²`. -/
def MoreauSmooth : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (X : Set M) (f : M → ℝ) (η : ℝ) (x y p q : M), 0 < η → IsProximalPoint X f η x p →
      IsProximalPoint X f η y q →
      moreauEnvelope X f η y ≤ moreauEnvelope X f η x + ⟪-(η⁻¹ • logMap x p), logMap x y⟫ +
        zeta κ (dist x p) / (2 * η) * dist x y ^ 2

/-- **Theorem 11, on a set.** Under the upper cosine inequality, if every point `x` of a set
`X'` has the proximal point `prox x`, at distance at most `D` from `x`, then the Moreau envelope
is `(ζ_D / η)`-smooth on `X'` with the gradient `-η⁻¹ • logMap x (prox x)`. -/
def MoreauSmoothOn : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (X X' : Set M) (f : M → ℝ) (η D : ℝ) (prox : M → M), 0 < η →
      (∀ x ∈ X', IsProximalPoint X f η x (prox x)) → (∀ x ∈ X', dist x (prox x) ≤ D) →
      GSmoothOn X' (moreauEnvelope X f η) (fun x => -(η⁻¹ • logMap x (prox x))) (zeta κ D / η)

/-- **Proposition 18.** For curvature bounds with `κmax ≤ 0`, let `f` be geodesically convex on
the geodesically convex set `X`, let `p` and `q` be proximal points of `x` and `y`, and let
`D ≥ d(x, q), d(y, q)`. Then the gradients `-η⁻¹ • logMap x p` and `-η⁻¹ • logMap y q` of the
Moreau envelope satisfy
`‖η⁻¹ • logMap x p - transport y x (η⁻¹ • logMap y q)‖ ≤ ((1 + ζ_D) / η) d(x, y)`. -/
def MoreauGradLipschitz : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (η D : ℝ) (x y p q : M), GConvexSet X →
      GeodesicallyConvexOn X f → 0 < η → IsProximalPoint X f η x p →
      IsProximalPoint X f η y q → dist x q ≤ D → dist y q ≤ D →
      ‖η⁻¹ • logMap x p - transport y x (η⁻¹ • logMap y q)‖ ≤
        (1 + zeta κmin D) / η * dist x y

/-- **Lemma 10, in a quantitative form.** In the situation of Proposition 18, with
`D ≥ d(x, p), d(x, q), d(y, q)`: the Moreau envelope `M` satisfies
`|M(y) - M(x) - ⟪-η⁻¹ • logMap x p, logMap x y⟫| ≤ ((3 ζ_D + 2) / (2η)) d(x, y)²`. So
`-η⁻¹ • logMap x p` is the gradient of `M` at `x`. -/
def MoreauGradient : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (η D : ℝ) (x y p q : M), GConvexSet X →
      GeodesicallyConvexOn X f → 0 < η → IsProximalPoint X f η x p →
      IsProximalPoint X f η y q → dist x p ≤ D → dist x q ≤ D → dist y q ≤ D →
      |moreauEnvelope X f η y - moreauEnvelope X f η x -
          ⟪-(η⁻¹ • logMap x p), logMap x y⟫| ≤
        (3 * zeta κmin D + 2) / (2 * η) * dist x y ^ 2

/-- **The proximal point method is gradient descent on the Moreau envelope.** For `η ≠ 0` and a
map `prox`, a sequence is a run of gradient descent with step size `η` for the field
`-η⁻¹ • logMap x (prox x)` if and only if `z (t + 1) = prox (z t)` for all `t`. -/
def MoreauProximalIsGD : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (η : ℝ) (prox : M → M)
    (z : ℕ → M), η ≠ 0 →
    (IsRGDRun (fun x => -(η⁻¹ • logMap x (prox x))) η z ↔ ∀ t, z (t + 1) = prox (z t))

/-! ### The composite method -/

/-- **One step of the composite method.** Let `X` be geodesically convex, let `f` be convex and
`L`-smooth on `X` with the gradient `gf`, `L ≥ 0`, let `F = f + g` be strongly geodesically
convex on `X` with modulus `μ > 0`, and let `xs` minimize `F` over `X`. If `x'` is a step of the
composite method from `x ∈ X`, then for every `α ∈ [0, 1]`:
`F(x') - F(xs) ≤ (1 - α + α² L / μ) (F(x) - F(xs))`. -/
def CompositeStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f g : M → ℝ)
    (gf : ∀ x, T x) (L μ α : ℝ) (xs x x' : M), GConvexSet X → GConvexOn X f gf →
    GSmoothOn X f gf L → 0 ≤ L → StronglyGeodesicallyConvexOn X (fun y => f y + g y) μ →
    0 < μ → xs ∈ X → (∀ y ∈ X, f xs + g xs ≤ f y + g y) → x ∈ X →
    IsCompositeStep X gf g L x x' → α ∈ Set.Icc (0 : ℝ) 1 →
    f x' + g x' - (f xs + g xs) ≤ (1 - α + α ^ 2 * (L / μ)) * (f x + g x - (f xs + g xs))

/-- **Proposition 5.** In the same situation with `L > 0`, for a sequence in which every point
is a step of the composite method from the previous one, starting in `X`: with
`q = min (μ / (4 L)) (1 / 2)`, the gap of `F` satisfies
`F(x (t + 1)) - F(xs) ≤ (1 - q) (F(x t) - F(xs))` and
`F(x t) - F(xs) ≤ (1 - q)^t (F(x 0) - F(xs))`; and for `ε > 0`, `F(x t) - F(xs) ≤ ε` as soon
as `q t ≥ log ((F(x 0) - F(xs)) / ε)`. -/
def CompositeRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f g : M → ℝ)
    (gf : ∀ x, T x) (L μ : ℝ) (xs : M) (x : ℕ → M), GConvexSet X → GConvexOn X f gf →
    GSmoothOn X f gf L → 0 < L → StronglyGeodesicallyConvexOn X (fun y => f y + g y) μ →
    0 < μ → xs ∈ X → (∀ y ∈ X, f xs + g xs ≤ f y + g y) → x 0 ∈ X →
    (∀ t, IsCompositeStep X gf g L (x t) (x (t + 1))) →
    ∀ t : ℕ,
      f (x (t + 1)) + g (x (t + 1)) - (f xs + g xs) ≤
          (1 - min (μ / (4 * L)) (1 / 2)) * (f (x t) + g (x t) - (f xs + g xs)) ∧
        f (x t) + g (x t) - (f xs + g xs) ≤
          (1 - min (μ / (4 * L)) (1 / 2)) ^ t * (f (x 0) + g (x 0) - (f xs + g xs)) ∧
        ∀ ε : ℝ, 0 < ε →
          Real.log ((f (x 0) + g (x 0) - (f xs + g xs)) / ε) ≤
            min (μ / (4 * L)) (1 / 2) * t →
          f (x t) + g (x t) - (f xs + g xs) ≤ ε

/-! ### Implementing the inexact proximal step -/

/-- **Lemma 14, the error of a point.** Let the Hessian bound hold. Let `p` be a stationary
point of the proximal problem at `z`, `η • grad p = logMap p z`, with `η ≥ 0`, and let
`‖grad z' - transport p z' (grad p)‖ ≤ L d(z', p)`. If `D` bounds the distances from `z` along
the geodesic from `z'` to `p`, with `D √κmax < π` if `κmax > 0`, then
`‖η • grad z' - logMap z' z‖ ≤ (η L + max ζ_D (-δ_D)) d(z', p)`. -/
def ProxError : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ),
    HessianBound M κmin κmax →
    ∀ (grad : ∀ x, T x) (η L D : ℝ) (z z' p : M), 0 ≤ η → η • grad p = logMap p z →
      ‖grad z' - transport p z' (grad p)‖ ≤ L * dist z' p →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic z' p t) ≤ D) →
      (0 < κmax → D * √κmax < Real.pi) →
      ‖η • grad z' - logMap z' z‖ ≤ (η * L + max (zeta κmin D) (-delta κmax D)) * dist z' p

/-- **Lemma 14.** In the same situation, let `K = η L + max ζ_D (-δ_D)`, let `C, Δ, β ≥ 0` with
`C (2 K² + 2 Δ β) ≤ Δ β`, and let `d(z', p)² ≤ C d(z, p)²`. Then the second criterion of the
inexact proximal point method holds for the step from `z` to `z'`,
`‖η • grad z' - logMap z' z‖² ≤ Δ β d(z', z)²`; and if `C ≤ 1/4`, so does the first,
`d(z', p) ≤ d(z, p) / 2`. -/
def ProxCriterion : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ),
    HessianBound M κmin κmax →
    ∀ (grad : ∀ x, T x) (η L D Δ β C : ℝ) (z z' p : M), 0 ≤ η → 0 ≤ C → 0 ≤ Δ → 0 ≤ β →
      η • grad p = logMap p z → ‖grad z' - transport p z' (grad p)‖ ≤ L * dist z' p →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic z' p t) ≤ D) →
      (0 < κmax → D * √κmax < Real.pi) →
      C * (2 * (η * L + max (zeta κmin D) (-delta κmax D)) ^ 2 + 2 * (Δ * β)) ≤ Δ * β →
      dist z' p ^ 2 ≤ C * dist z p ^ 2 →
      ‖η • grad z' - logMap z' z‖ ^ 2 ≤ Δ * β * dist z' z ^ 2 ∧
        (C ≤ 1 / 4 → dist z' p ≤ dist z p / 2)

/-- **Proposition 8, the composite method for the proximal problem.** Let the lower cosine
inequality hold for `κ`. Let `X` be geodesically convex and `z ∈ X`, let `D` bound the distances
from `z` along the geodesics between points of `X`, with `D √κ < π` if `κ > 0`, and let
`δ_D > 0`. Let `f` be convex and `L`-smooth on `X` with the gradient `gf`, `L > 0`, and let
`p ∈ X` minimize `f + (L/2) d(·, z)²` over `X`, with `gf p = L • logMap p z`. For the composite
method for `f` and `g = (L/2) d(·, z)²` started at `z`:
`d(y s, p)² ≤ (2 / δ_D) (1 - δ_D / 4)^s d(z, p)²`. -/
def CompositeProx : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ →
    ∀ (X : Set M) (f : M → ℝ) (gf : ∀ x, T x) (L D : ℝ) (z p : M) (y : ℕ → M), GConvexSet X →
      0 < L → GConvexOn X f gf → GSmoothOn X f gf L → z ∈ X → p ∈ X →
      (∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic a b t) ≤ D) →
      (0 < κ → D * √κ < Real.pi) → 0 < delta κ D →
      (∀ w ∈ X, f p + L * (dist p z ^ 2 / 2) ≤ f w + L * (dist w z ^ 2 / 2)) →
      gf p = L • logMap p z → y 0 = z →
      (∀ s, IsCompositeStep X gf (fun w => L * (dist w z ^ 2 / 2)) L (y s) (y (s + 1))) →
      ∀ s : ℕ, dist (y s) p ^ 2 ≤ 2 / delta κ D * (1 - delta κ D / 4) ^ s * dist z p ^ 2

/-- **Proposition 8, composite gradient descent implements the criteria.** In the same
situation, with `f` convex on `X` with an `L`-Lipschitz gradient `gf` (which makes `f` an
`L`-smooth function), let the Hessian bound hold for `[κmin, κ]`. Let `0 < C ≤ 1/4`,
`Δ, β ≥ 0` and
`C (2 (1 + ζ_D)² + 2 Δ β) ≤ Δ β`. Then for every `s` with
`(δ_D / 4) s ≥ log (2 / (δ_D C))`, the point `y s` satisfies the two criteria of the inexact
proximal point method for the step from `z` with `η = 1 / L`:
`d(y s, p) ≤ d(z, p) / 2` and `‖(1 / L) • gf (y s) - logMap (y s) z‖² ≤ Δ β d(y s, z)²`. -/
def CompositeImplements : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κ : ℝ), CosineLower M κ →
    HessianBound M κmin κ →
    ∀ (X : Set M) (f : M → ℝ) (gf : ∀ x, T x) (L D C Δ β : ℝ) (z p : M) (y : ℕ → M),
      GConvexSet X → 0 < L → GConvexOn X f gf → GLipschitzGradOn X gf L → z ∈ X → p ∈ X →
      (∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic a b t) ≤ D) →
      (0 < κ → D * √κ < Real.pi) → 0 < delta κ D →
      (∀ w ∈ X, f p + L * (dist p z ^ 2 / 2) ≤ f w + L * (dist w z ^ 2 / 2)) →
      gf p = L • logMap p z → y 0 = z →
      (∀ s, IsCompositeStep X gf (fun w => L * (dist w z ^ 2 / 2)) L (y s) (y (s + 1))) →
      0 < C → C ≤ 1 / 4 → 0 ≤ Δ → 0 ≤ β →
      C * (2 * (1 + zeta κmin D) ^ 2 + 2 * (Δ * β)) ≤ Δ * β →
      ∀ s : ℕ, Real.log (2 / delta κ D / C) ≤ delta κ D / 4 * s →
        dist (y s) p ≤ dist z p / 2 ∧
          ‖(1 / L) • gf (y s) - logMap (y s) z‖ ^ 2 ≤ Δ * β * dist (y s) z ^ 2

/-! ### Examples and reductions -/

/-- **Remark 13, the reduction.** For `R > 0`, `ε ≥ 0` and `F = f + (ε / (2 R²)) d(·, x₀)²`, a
point `x̂` with `F(x̂) ≤ F(z) + ε / 2` for all `z` satisfies `f(x̂) ≤ f(x) + ε` for every point `x`
with `d(x, x₀) ≤ R`. -/
def RegularizedReduction : Prop :=
  ∀ {M : Type u} [MetricSpace M] (f : M → ℝ) (x₀ xh : M) (R ε : ℝ), 0 < R → 0 ≤ ε →
    (∀ z, f xh + ε / (2 * R ^ 2) * dist xh x₀ ^ 2 ≤
      f z + ε / (2 * R ^ 2) * dist z x₀ ^ 2 + ε / 2) →
    ∀ x, dist x x₀ ≤ R → f xh ≤ f x + ε

/-- **Remark 13, the distance.** For `R > 0` and `ε > 0`, a minimizer of
`F = f + (ε / (2 R²)) d(·, x₀)²` is at most as far from `x₀` as any minimizer of `f`. -/
def RegularizedDistance : Prop :=
  ∀ {M : Type u} [MetricSpace M] (f : M → ℝ) (x₀ xh xs : M) (R ε : ℝ), 0 < R → 0 < ε →
    (∀ z, f xh + ε / (2 * R ^ 2) * dist xh x₀ ^ 2 ≤ f z + ε / (2 * R ^ 2) * dist z x₀ ^ 2) →
    (∀ z, f xs ≤ f z) → dist xh x₀ ≤ dist xs x₀

/-- **Remark 13, the constants.** Let the upper cosine inequality hold for `κmin` and the lower
one for `κmax`. On a set `X` within distance `D` of `x₀` whose geodesics stay within distance
`D` of `x₀` (with `D √κmax < π` if `κmax > 0`), if `f` is `L`-smooth and `μ`-strongly convex with
the gradient `g`, then `f + (ε / R²) (d(·, x₀)² / 2)` with the gradient
`g - (ε / R²) log_x x₀` is `(L + ζ_D ε / R²)`-smooth and `(μ + δ_D ε / R²)`-strongly convex. -/
def RegularizedConstants : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ) (X : Set M)
    (f : M → ℝ) (g : ∀ x, T x) (L μ D R ε : ℝ) (x₀ : M),
    CosineUpper M κmin → CosineLower M κmax → 0 ≤ ε → 0 < R → X ⊆ Metric.closedBall x₀ D →
    (∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist x₀ (geodesic x y t) ≤ D) →
    (0 < κmax → D * √κmax < Real.pi) → GSmoothOn X f g L → StronglyGConvexOn X f g μ →
      GSmoothOn X (fun x => f x + ε / R ^ 2 * (dist x x₀ ^ 2 / 2))
          (fun x => g x + (ε / R ^ 2) • -logMap x x₀) (L + ε / R ^ 2 * zeta κmin D) ∧
        StronglyGConvexOn X (fun x => f x + ε / R ^ 2 * (dist x x₀ ^ 2 / 2))
          (fun x => g x + (ε / R ^ 2) • -logMap x x₀) (μ + ε / R ^ 2 * delta κmax D)

/-- **Proposition 30, the Karcher mean.** Let the cosine inequalities hold for `κmin` and for
some `κmax ≤ 0`. A minimizer of the Karcher function of `n ≥ 1` points of a geodesically convex
set `X` lies in `X`, if it has a metric projection onto `X`. -/
def KarcherMean : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ) (X : Set M) (n : ℕ)
    (y : Fin n → M) (xs p : M), CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 →
    GConvexSet X → 0 < n → (∀ i, y i ∈ X) → (∀ z, karcher y xs ≤ karcher y z) →
      IsProjection X xs p → xs ∈ X

/-- **Remark 16 on the sphere.** In a real inner product space with three orthonormal vectors
there are a cap of the sphere of radius less than `π/2`, a geodesically convex arc `X` in it and
two points `x̂`, `ŷ` whose metric projections `x`, `y` onto `X` are farther apart than they are,
and the Moreau envelope of the indicator of `X` is not geodesically convex on the cap. -/
def SphereArcProx : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e₁ e₂ e₃ : V),
    ⟪e₁, e₁⟫ = 1 → ⟪e₂, e₂⟫ = 1 → ⟪e₃, e₃⟫ = 1 → ⟪e₁, e₂⟫ = 0 → ⟪e₁, e₃⟫ = 0 → ⟪e₂, e₃⟫ = 0 →
    ∃ (c : Lemmata.ConstantCurvature.Sphere V) (R : ℝ) (hR : R < Real.pi / 2) (X : Set (c.Cap R hR))
      (x y xh yh : c.Cap R hR),
      GConvexSet X ∧ IsProjection X xh x ∧ IsProjection X yh y ∧ dist xh yh < dist x y ∧
        ¬GeodesicallyConvexOn Set.univ (moreauEnvelope X (fun _ => 0) 1)

/-! ### Existence on compact sets -/

/-- **Proximal points exist on compact sets.** If `X` is compact and nonempty and `h` is lower
semicontinuous on `X`, then every point `z` has a proximal point for `h` on `X`, for every
parameter `η`. -/
def ProximalExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (h : M → ℝ) (η : ℝ) (z : M),
    IsCompact X → X.Nonempty → LowerSemicontinuousOn h X → ∃ p, IsProximalPoint X h η z p

/-- **Projections exist on compact sets.** Every point has a metric projection onto a compact
nonempty set. -/
def ProjectionExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (x : M),
    IsCompact X → X.Nonempty → ∃ p, IsProjection X x p

/-- **Composite steps exist on compact sets.** Let the lower cosine inequality hold for some
`κ ≤ 0`. If `X` is compact and nonempty and `g` is lower semicontinuous on `X`, then from every
point `x`, for every gradient field `gf` and every `L`, there is a composite step. -/
def CompositeExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ) (X : Set M) (gf : ∀ x, T x)
    (g : M → ℝ) (L : ℝ) (x : M), CosineLower M κ → κ ≤ 0 → IsCompact X → X.Nonempty →
    LowerSemicontinuousOn g X → ∃ x', IsCompositeStep X gf g L x x'

/-! ### The gradient of the Moreau envelope in every curvature -/

section Gradient

open Filter Topology

/-- **Proposition 31, Danskin's theorem, in a form that holds.** Let `φ` be the maximum over a
compact set `Y` of a family `h x'`, attained near `x`, with the unique maximizer `y*` at `x`,
and let `h x` be upper semicontinuous on `Y`. Let the members have first-order expansions at
`x` uniformly in `y ∈ Y`, with vectors `G y` that are bounded on `Y` and continuous at `y*`.
Then `φ` has the first-order expansion at `x` with the vector `G y*`. -/
def DanskinTheorem : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [TopologicalSpace N]
    (Y : Set N) (h : M → N → ℝ) (φ : M → ℝ) (x : M) (ys : N) (G : N → T x) (K : ℝ),
    IsCompact Y → ys ∈ Y → (∀ x', ∀ y ∈ Y, h x' y ≤ φ x') →
    (∀ᶠ x' in 𝓝 x, ∃ y ∈ Y, φ x' = h x' y) → φ x = h x ys →
    (∀ y ∈ Y, h x y = φ x → y = ys) → UpperSemicontinuousOn (h x) Y →
    (∀ y ∈ Y, ‖G y‖ ≤ K) → ContinuousWithinAt G Y ys →
    (∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y ∈ Y,
      |h x' y - h x y - ⟪G y, logMap x x'⟫| ≤ ε * dist x x') →
      Tendsto (fun x' => (φ x' - φ x - ⟪G ys, logMap x x'⟫) / dist x x') (𝓝 x) (𝓝 0)

/-- **Proposition 31 as printed is false.** The function `h(x, y) = -y + 2 min(|x|, y)` on
`ℝ × [0, 1]` is continuous, `y = 0` is the unique maximizer of `h(0, ·)`, and `h(·, 0) = 0`.
But for `t ∈ [0, 1]` the maximum of `h(t, ·)` over `[0, 1]` is `t`, attained at `y = t`. -/
def DanskinPrinted : Prop :=
  Continuous (fun p : ℝ × ℝ => danskinExample p.1 p.2) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, danskinExample 0 y ≤ danskinExample 0 0 ∧
      (danskinExample 0 y = danskinExample 0 0 → y = 0)) ∧
    (∀ x, danskinExample x 0 = 0) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ y ∈ Set.Icc (0 : ℝ) 1, danskinExample t y ≤ t) ∧
      danskinExample t t = t

/-- **Lemma 10 in every curvature.** Let the two cosine inequalities hold, let `X` be compact
and `f` lower semicontinuous on `X`, and let `p` be the unique proximal point of `x` for `f`
on `X` with the parameter `η > 0`. Let `d(a, x) ≤ D` for `a ∈ X`, let `r > 0` with
`(D + r) √κmax < π` if `κmax > 0`, and let the logarithm at `x` be continuous at `p` within
`X`. Then the Moreau envelope has the first-order expansion at `x` with the vector
`-η⁻¹ log_x p`. -/
def MoreauGradientCurved : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ) (X : Set M)
    (f : M → ℝ) (η D r : ℝ) (x p : M), CosineUpper M κmin → CosineLower M κmax →
    IsCompact X → LowerSemicontinuousOn f X → 0 < η → IsProximalPoint X f η x p →
    (∀ q, IsProximalPoint X f η x q → q = p) → (∀ a ∈ X, dist a x ≤ D) → 0 < r →
    (0 < κmax → (D + r) * √κmax < Real.pi) → ContinuousWithinAt (logMap x) X p →
      Tendsto (fun y => (moreauEnvelope X f η y - moreauEnvelope X f η x -
        ⟪-(η⁻¹ • logMap x p), logMap x y⟫) / dist x y) (𝓝 x) (𝓝 0)

/-- **Uniqueness of proximal points in every curvature.** Let `X` be geodesically convex, `f`
be `(-ρ)`-strongly convex along geodesics on `X`, let `D` bound the distances from `x` to the
points of geodesics of `X`, with `D √κ < π` if `κ > 0`, and let `η⁻¹ δ_D > ρ`. Then `x` has at
most one proximal point. -/
def ProxUnique : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ) (X : Set M) (f : M → ℝ)
    (ρ η D : ℝ) (x p q : M), CosineLower M κ → GConvexSet X → 0 < η →
    StronglyGeodesicallyConvexOn X f (-ρ) →
    (∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist x (geodesic a b t) ≤ D) →
    (0 < κ → D * √κ < Real.pi) → 0 < η⁻¹ * delta κ D - ρ →
    IsProximalPoint X f η x p → IsProximalPoint X f η x q → q = p

/-- **Lemma 10 fails without a unique proximal point.** In a real inner product space with three
orthonormal vectors there are a cap of the sphere of radius less than `π/2`, a compact
geodesically convex set `X` in it (an arc) and a point `y` with two different proximal points for
`f = 0` and `η = 1`, such that the Moreau envelope has no first-order expansion at `y`. -/
def MoreauGradientFails : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e₁ e₂ e₃ : V),
    ⟪e₁, e₁⟫ = 1 → ⟪e₂, e₂⟫ = 1 → ⟪e₃, e₃⟫ = 1 → ⟪e₁, e₂⟫ = 0 → ⟪e₁, e₃⟫ = 0 → ⟪e₂, e₃⟫ = 0 →
    ∃ (c : Lemmata.ConstantCurvature.Sphere V) (R : ℝ) (hR : R < Real.pi / 2)
      (X : Set (c.Cap R hR)) (y p q : c.Cap R hR),
      GConvexSet X ∧ IsCompact X ∧ IsProximalPoint X (fun _ => 0) 1 y p ∧
        IsProximalPoint X (fun _ => 0) 1 y q ∧ p ≠ q ∧
        ¬∃ g : Lemmata.ConstantCurvature.Sphere.tangent y.point,
          Tendsto (fun z => (moreauEnvelope X (fun _ => 0) 1 z -
            moreauEnvelope X (fun _ => 0) 1 y - ⟪g, logMap y z⟫) / dist y z) (𝓝 y) (𝓝 0)

/-- **Lemma 10 on caps.** In a cap of the sphere of radius less than `π/2`, for a compact set
`X`, a lower semicontinuous `f` and `η > 0`, if `x` has a unique proximal point `p`, the Moreau
envelope has the first-order expansion at `x` with the vector `-η⁻¹ log_x p`. -/
def MoreauGradientCap : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : Lemmata.ConstantCurvature.Sphere V) (R : ℝ) (hR : R < Real.pi / 2)
    (X : Set (c.Cap R hR)) (f : c.Cap R hR → ℝ) (η : ℝ) (x p : c.Cap R hR),
    IsCompact X → LowerSemicontinuousOn f X → 0 < η → IsProximalPoint X f η x p →
    (∀ q, IsProximalPoint X f η x q → q = p) →
      Tendsto (fun y => (moreauEnvelope X f η y - moreauEnvelope X f η x -
        ⟪-(η⁻¹ • logMap x p), logMap x y⟫) / dist x y) (𝓝 x) (𝓝 0)

end Gradient

end Lemmata.RiemannianGD
