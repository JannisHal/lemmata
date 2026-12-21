module

public import Lemmata.Riemannian.Main

@[expose] public section

/-!
# Riemannian gradient descent: the algorithm, and the Moreau envelope

A run of Riemannian gradient descent is a sequence of points in which each step leaves the
current point in the direction of the negative gradient: `logMap (x t) (x (t + 1))` is
`-η • grad (x t)`. On a space with an exponential map this is
`x (t + 1) = expMap (x t) (-η • grad (x t))`.

The Moreau envelope of a function is the value of its proximal problem, as a function of the
point. A step of the composite method minimizes a model of `f + g` in which only `f` is
replaced by its quadratic upper bound.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Riemannian gradient descent.** The sequence `x` is a run of gradient descent with step
size `η` for the field `grad` if `logMap (x t) (x (t + 1)) = -η • grad (x t)` for all `t`. For a
field of subgradients this is the subgradient method. -/
def IsRGDRun (grad : ∀ x, T x) (η : ℝ) (x : ℕ → M) : Prop :=
  ∀ t, logMap (x t) (x (t + 1)) = -(η • grad (x t))

/-- **A step of the composite method.** For a function `f + g`, where `f` has the gradient
field `gf` and is `L`-smooth: the point `x'` minimizes over `X` the model
`y ↦ ⟪gf x, logMap x y⟫ + (L/2) d(x, y)² + g(y)` of `f + g` at `x`. -/
def IsCompositeStep (X : Set M) (gf : ∀ x, T x) (g : M → ℝ) (L : ℝ) (x x' : M) : Prop :=
  x' ∈ X ∧ ∀ y ∈ X, ⟪gf x, logMap x x'⟫ + L / 2 * dist x x' ^ 2 + g x' ≤
    ⟪gf x, logMap x y⟫ + L / 2 * dist x y ^ 2 + g y

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- **The Moreau envelope** of `f` on `X` with parameter `η`: the infimum over `z ∈ X` of
`f(z) + d(z, x)² / (2η)`. If `x` has a proximal point, the infimum is attained there. -/
noncomputable def moreauEnvelope (X : Set M) (f : M → ℝ) (η : ℝ) (x : M) : ℝ :=
  ⨅ z : X, (f z + dist (z : M) x ^ 2 / (2 * η))

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- **The Karcher function** of `n` points `yᵢ`: `(1 / (2n)) Σᵢ d(x, yᵢ)²`. Its minimizer is the
Karcher mean. -/
noncomputable def karcher {n : ℕ} (y : Fin n → M) (x : M) : ℝ :=
  (∑ i, dist x (y i) ^ 2) / (2 * n)

/-- **The function of the example to Proposition 31**: `h(x, y) = -y + 2 min(|x|, y)`. -/
def danskinExample (x y : ℝ) : ℝ := -y + 2 * min |x| y

end Lemmata.RiemannianGD
