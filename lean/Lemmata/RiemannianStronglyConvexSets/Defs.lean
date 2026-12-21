module

public import Lemmata.Riemannian.Main
public import Lemmata.ConstantCurvature.Main

@[expose] public section

/-!
# Strongly convex sets: definitions

The notions of strong convexity of a set in a geodesic space, with respect to a distance
function `d` that may differ from the distance of the space: geodesic strong convexity,
Riemannian strong convexity, double geodesic strong convexity, the Riemannian scaling inequality
and its approximate form, and the double exponential map with its residual, a step of the Riemannian Frank–Wolfe algorithm,
and the exit time of a great circle from a cap of the sphere.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v w

section Euclid

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Strong convexity of a set in an inner product space**, with modulus `α`: for `p, q ∈ K`
and `t ∈ [0, 1]`, the ball of radius `α t (1 - t) ‖p - q‖²` around `(1 - t) p + t q` lies in
`K`. -/
def EuclidStronglyConvex (K : Set E) (α : ℝ) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : E,
    ‖z‖ ≤ α * (t * (1 - t)) * ‖p - q‖ ^ 2 → (1 - t) • p + t • q + z ∈ K

/-- **The scaling inequality** in an inner product space: if `v ∈ K` maximizes `⟪w, ·⟫` on `K`,
then `⟪w, v - x⟫ ≥ α ‖w‖ ‖v - x‖²` for every `x ∈ K`. -/
def EuclidScaling (K : Set E) (α : ℝ) : Prop :=
  ∀ w : E, ∀ v ∈ K, (∀ z ∈ K, ⟪w, z⟫ ≤ ⟪w, v⟫) → ∀ x ∈ K, α * ‖w‖ * ‖v - x‖ ^ 2 ≤ ⟪w, v - x⟫

end Euclid

section Space

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Smoothness with respect to `d`** on `X`: `f(y) ≤ f(x) + ⟪grad x, log_x y⟫ + (L/2) d(x, y)²`
for `x, y ∈ X`. For `d` the distance of the space this is `GSmoothOn` of the core. -/
def GSmoothWrt (d : M → M → ℝ) (X : Set M) (f : M → ℝ) (grad : ∀ x, T x) (L : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪grad x, logMap x y⟫ + L / 2 * d x y ^ 2

/-- **Strong geodesic convexity with respect to `d`** on `X`, along geodesics:
`f(γ_{xy}(t)) ≤ (1 - t) f(x) + t f(y) - (μ/2) t (1 - t) d(x, y)²`. -/
def StronglyConvexWrt (d : M → M → ℝ) (X : Set M) (f : M → ℝ) (μ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f (geodesic x y t) ≤ (1 - t) * f x + t * f y - μ / 2 * (t * (1 - t)) * d x y ^ 2

/-- **Equivalence of distances**: `l ‖log_x y‖ ≤ d(x, y) ≤ L ‖log_x y‖` for all points. -/
def DistanceEquivalence (d : M → M → ℝ) (l L : ℝ) : Prop :=
  ∀ x y : M, l * ‖logMap x y‖ ≤ d x y ∧ d x y ≤ L * ‖logMap x y‖

/-- **Geodesic strong convexity** of a set `C` with respect to `d`: for `x, y ∈ C` and
`t ∈ [0, 1]`, every point `z` with `d(γ_{xy}(t), z) ≤ α t (1 - t) d(x, y)²` lies in `C`. -/
def GeodesicStronglyConvex (d : M → M → ℝ) (C : Set M) (α : ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : M,
    d (geodesic x y t) z ≤ α * (t * (1 - t)) * d x y ^ 2 → z ∈ C

/-- **Riemannian strong convexity**: for every `x ∈ C`, the set `log_x C` is `α`-strongly convex
in the tangent space at `x`. -/
def RiemannianStronglyConvex (C : Set M) (α : ℝ) : Prop :=
  ∀ x ∈ C, EuclidStronglyConvex (logMap x '' C) α

/-- **Double geodesic strong convexity** with respect to `d`: for `x, y ∈ C`, `t ∈ [0, 1]` and a
tangent vector `z` at `γ_{xy}(t)` with `‖z‖ ≤ α t (1 - t) d(x, y)²`, some point of `C` has the
logarithm `z` at `γ_{xy}(t)`, that is, `exp_{γ_{xy}(t)} z` exists and lies in `C`. -/
def DoubleGeodesicStronglyConvex (d : M → M → ℝ) (C : Set M) (α : ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : T (geodesic x y t),
    ‖z‖ ≤ α * (t * (1 - t)) * d x y ^ 2 → ∃ c ∈ C, logMap (geodesic x y t) c = z

/-- **The Riemannian scaling inequality**: for `x ∈ C`, a tangent vector `w` at `x` and a point
`v ∈ C` maximizing `⟪w, log_x ·⟫` on `C`, `⟪w, log_x v⟫ ≥ α ‖w‖ ‖log_x v‖²`. -/
def ScalingInequality (C : Set M) (α : ℝ) : Prop :=
  ∀ x ∈ C, ∀ w : T x, ∀ v ∈ C, (∀ z ∈ C, ⟪w, logMap x z⟫ ≤ ⟪w, logMap x v⟫) →
    α * ‖w‖ * ‖logMap x v‖ ^ 2 ≤ ⟪w, logMap x v⟫

/-- **The approximate Riemannian scaling inequality** with respect to `d` and the residual `r`:
for `x ∈ C`, `w` and a maximizer `v` as above, `⟪w, log_x v⟫ ≥ α ‖w‖ d(v, x)² + ⟪w, r x w v⟫`. -/
def ApproxScalingInequality (d : M → M → ℝ) (C : Set M) (α : ℝ)
    (r : ∀ x : M, T x → M → T x) : Prop :=
  ∀ x ∈ C, ∀ w : T x, ∀ v ∈ C, (∀ z ∈ C, ⟪w, logMap x z⟫ ≤ ⟪w, logMap x v⟫) →
    α * ‖w‖ * d v x ^ 2 + ⟪w, r x w v⟫ ≤ ⟪w, logMap x v⟫

/-- **A step of the Riemannian Frank–Wolfe algorithm** from `x` to `x'` with the short step: `v`
is a point of `C` minimizing `⟪grad x, log_x ·⟫` on `C`, and `x'` is the point `γ_{xv}(s)` for a
step `s ∈ [0, 1]` minimizing `σ ⟪grad x, log_x v⟫ + σ² (L / 2) d(x, v)²` over `σ ∈ [0, 1]`. -/
def IsRFWStep (C : Set M) (grad : ∀ x, T x) (L : ℝ) (x v x' : M) : Prop :=
  v ∈ C ∧ (∀ z ∈ C, ⟪grad x, logMap x v⟫ ≤ ⟪grad x, logMap x z⟫) ∧
    ∃ s ∈ Set.Icc (0 : ℝ) 1, x' = geodesic x v s ∧ ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      s * ⟪grad x, logMap x v⟫ + s ^ 2 * (L / 2) * dist x v ^ 2 ≤
        σ * ⟪grad x, logMap x v⟫ + σ ^ 2 * (L / 2) * dist x v ^ 2

variable [HasExpMap M T]

/-- **The double exponential map**: `exp_x(u, w) = exp_{exp_x u} (Γ_x^{exp_x u} w)`. -/
noncomputable def doubleExp (x : M) (u w : T x) : M :=
  expMap (expMap x u) (transport x (expMap x u) w)

/-- **The residual of the exponential map operator**: `R_x(u, w) = log_x (exp_x(u, w)) - u - w`,
so that `exp_x(u, w) = exp_x(u + w + R_x(u, w))`. -/
noncomputable def residual (x : M) (u w : T x) : T x :=
  logMap x (doubleExp x u w) - u - w

/-- **Cubic growth of the residual** at the vectors that occur: for `x, v ∈ C`, `t ∈ [0, 1]` and
`‖ζ‖ ≤ α t (1 - t) d(x, v)²`, with `u = t log_x v`,
`‖R_x(u, ζ)‖ ≤ C ‖u‖² ‖ζ‖ + C ‖u‖ ‖ζ‖²`. The condition of Theorem 7.2, required there for all
tangent vectors with the maximum instead of the sum, implies it. -/
def ResidualGrowth (d : M → M → ℝ) (C : Set M) (α Cr : ℝ) : Prop :=
  ∀ x ∈ C, ∀ v ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ζ : T x, ‖ζ‖ ≤ α * (t * (1 - t)) * d x v ^ 2 →
    ‖residual x (t • logMap x v) ζ‖ ≤
      Cr * ‖t • logMap x v‖ ^ 2 * ‖ζ‖ + Cr * ‖t • logMap x v‖ * ‖ζ‖ ^ 2

end Space

section Sphere

open Lemmata.ConstantCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The exit time from a cap**: `2 arctan((b + √(a² + b² - c²)) / (a + c))` with
`a = ⟪x₀, x⟫`, `b = ⟪x₀, p⟫` and `c = cos r`, for the cap of radius `r` around `x₀`, a point `x`
and a unit direction `p`. -/
noncomputable def exitTime (x x₀ : Sphere V) (p : V) (r : ℝ) : ℝ :=
  2 * Real.arctan ((⟪x₀.vec, p⟫ + √(⟪x₀.vec, x.vec⟫ ^ 2 + ⟪x₀.vec, p⟫ ^ 2 - Real.cos r ^ 2)) /
    (⟪x₀.vec, x.vec⟫ + Real.cos r))

/-- **The exit time printed in Proposition 9.3**, with `c = 1 - 2 sin(r/2)` in place of
`cos r`. -/
noncomputable def printedExitTime (x x₀ : Sphere V) (p : V) (r : ℝ) : ℝ :=
  2 * Real.arctan ((⟪x₀.vec, p⟫ + √(⟪x₀.vec, x.vec⟫ ^ 2 + ⟪x₀.vec, p⟫ ^ 2 -
    (1 - 2 * Real.sin (r / 2)) ^ 2)) / (⟪x₀.vec, x.vec⟫ + (1 - 2 * Real.sin (r / 2))))

end Sphere

section Hyperbolic

open Lemmata.ConstantCurvature

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The exit time from a ball of hyperbolic space**: for the geodesic from `x` in the unit
direction `p` and the ball of radius `r` around `x₀`, with `a = cosh d(x, x₀)`,
`b = (sinh d(x, x₀) / d(x, x₀)) ⟪p, log_x x₀⟫` and `c = cosh r`, the time
`log ((c + √(c² + b² - a²)) / (a - b))`. -/
noncomputable def hypExitTime (x x₀ : Hyperbolic W) (p : W) (r : ℝ) : ℝ :=
  Real.log ((Real.cosh r + √(Real.cosh r ^ 2 +
      (Real.sinh (dist x x₀) / dist x x₀ * ⟪p, logMap x x₀⟫) ^ 2 - Real.cosh (dist x x₀) ^ 2)) /
    (Real.cosh (dist x x₀) - Real.sinh (dist x x₀) / dist x x₀ * ⟪p, logMap x x₀⟫))

end Hyperbolic

end Lemmata.RiemannianStronglyConvexSets
