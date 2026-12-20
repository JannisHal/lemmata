module

public import Lemmata.ConstantCurvature.Defs.Geodesics
public import Lemmata.ConstantCurvature.Defs.Scaled
public import Lemmata.ConstantCurvature.Sphere.Cap

@[expose] public section

/-!
# Statements: spaces of constant curvature

The statements about the hyperboloid model: its points, the tangent frame, the distance, the
logarithm, the exponential map, the geodesics, the parallel transport and the law of cosines;
the three comparison inequalities of the core for hyperbolic space; and the scaling of a
geodesic space, which gives the hyperbolic spaces of every negative curvature. Then the sphere:
its angular distance, logarithm, exponential map and parallel transport, the caps of radius
below `π / 2` as geodesic spaces, and the comparison inequalities for caps of every positive
curvature. The instances that make `Hyperbolic V` and `Scaled s M` metric spaces, geodesic
spaces in the sense of the core and spaces with an exponential map are in `Defs`; those for the
sphere and its caps are in `Sphere`.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace
open Lemmata.Riemannian

universe u v

/-- **The points of the hyperboloid.** The vector of a point `x` satisfies `mink x x = -1` and
has a positive time coordinate; every such vector of `ℝ × V` is the vector of a point; and a
point is determined by its vector. -/
def HyperboloidPoints : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
    (∀ x : Hyperbolic V, mink x.vec x.vec = -1 ∧ 0 < x.vec.1) ∧
    (∀ ξ : ℝ × V, mink ξ ξ = -1 → 0 < ξ.1 → ∃ x : Hyperbolic V, x.vec = ξ) ∧
    Function.Injective (Hyperbolic.vec : Hyperbolic V → ℝ × V)

/-- **The reverse Cauchy–Schwarz inequality.** Two points have Minkowski product at most `-1`,
with equality only for equal points. -/
def ReverseCauchySchwarz : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    mink x.vec y.vec ≤ -1 ∧ (mink x.vec y.vec = -1 ↔ x = y)

/-- **The tangent frame.** The map `push x` takes `V` into the tangent space at `x`, the vectors
`ξ` with `mink x ξ = 0`; `pull x` is its inverse there; and on the tangent space `pull x` turns
the Minkowski form into the inner product of `V`. -/
def TangentFrame : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : Hyperbolic V),
    (∀ w : V, mink x.vec (x.push w) = 0 ∧ x.pull (x.push w) = w) ∧
    (∀ ξ : ℝ × V, mink x.vec ξ = 0 → x.push (x.pull ξ) = ξ) ∧
    (∀ ξ η : ℝ × V, mink x.vec ξ = 0 → mink x.vec η = 0 → ⟪x.pull ξ, x.pull η⟫ = mink ξ η)

/-- **The distance**: `cosh d(x, y) = -mink x y`. -/
def HyperbolicDistance : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    Real.cosh (dist x y) = -mink x.vec y.vec

/-- **The logarithm.** The ambient logarithm of `y` at `x` is tangent at `x` and has the square
`d(x, y)²`; the logarithm of the geodesic space is its image under `pull x`; and
`y = cosh d · x + (sinh d / d) · log_x y` with `d = d(x, y)`. -/
def HyperbolicLogarithm : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    mink x.vec (x.ambLog y) = 0 ∧ mink (x.ambLog y) (x.ambLog y) = dist x y ^ 2 ∧
    logMap x y = x.pull (x.ambLog y) ∧
    y.vec = Real.cosh (dist x y) • x.vec + (Real.sinh (dist x y) / dist x y) • x.ambLog y

/-- **The exponential map.** The point `exp_x w` is `cosh ‖w‖ · x + (sinh ‖w‖ / ‖w‖) · push x w`,
it has distance `‖w‖` from `x`, and the exponential map inverts the logarithm. -/
def HyperbolicExponential : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : Hyperbolic V) (w : V),
    (expMap x w).vec = Real.cosh ‖w‖ • x.vec + (Real.sinh ‖w‖ / ‖w‖) • x.push w ∧
    dist x (expMap x w) = ‖w‖ ∧ ∀ y : Hyperbolic V, expMap x (logMap x y) = y

/-- **The points of a geodesic.** For `x ≠ y` and `t ≥ 0`, with `d = d(x, y)`, the point at the
parameter `t` of the geodesic from `x` to `y` is
`(sinh ((1 - t) d) / sinh d) · x + (sinh (t d) / sinh d) · y`. -/
def HyperbolicGeodesic : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    dist x y ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      (geodesic x y t).vec =
        (Real.sinh ((1 - t) * dist x y) / Real.sinh (dist x y)) • x.vec +
          (Real.sinh (t * dist x y) / Real.sinh (dist x y)) • y.vec

/-- **Parallel transport.** The transport of the geodesic space is the ambient transport
`ξ ↦ ξ + (mink y ξ / (1 - mink x y)) (x + y)` between `push x` and `pull y`. The ambient
transport has values in the tangent space at `y`, preserves the Minkowski form on the tangent
space at `x`, fixes the vectors orthogonal to `y`, and takes the logarithm of `y` at `x` to minus
the logarithm of `x` at `y`. -/
def HyperbolicTransport : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Hyperbolic V),
    (∀ w : V, transport x y w = y.pull (x.ambTransport y (x.push w))) ∧
    (∀ ξ : ℝ × V, mink y.vec (x.ambTransport y ξ) = 0) ∧
    (∀ ξ η : ℝ × V, mink x.vec ξ = 0 → mink x.vec η = 0 →
      mink (x.ambTransport y ξ) (x.ambTransport y η) = mink ξ η) ∧
    (∀ ξ : ℝ × V, mink y.vec ξ = 0 → x.ambTransport y ξ = ξ) ∧
    x.ambTransport y (x.ambLog y) = -y.ambLog x

/-- **The hyperbolic law of cosines.** For three points `x`, `y`, `p`,
`cosh d(y, p) = cosh d(x, y) cosh d(x, p) - (sinh d(x, y) / d(x, y)) (sinh d(x, p) / d(x, p))
⟪log_x y, log_x p⟫`. The inner product of the logarithms is `d(x, y) d(x, p)` times the cosine of
the angle at `x`. -/
def HyperbolicLawOfCosines : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y p : Hyperbolic V),
    Real.cosh (dist y p) = Real.cosh (dist x y) * Real.cosh (dist x p) -
      Real.sinh (dist x y) / dist x y * (Real.sinh (dist x p) / dist x p) *
        ⟪logMap x y, logMap x p⟫

/-! ### The comparison inequalities -/

/-- **The trigonometric distance bound** in the hyperbolic plane of curvature `κ < 0`. Let `a`,
`b`, `c` be the sides of a triangle and `k` the cosine of the angle between the sides `a` and
`b`, so that the law of cosines
`cosh (√|κ| c) = cosh (√|κ| a) cosh (√|κ| b) - sinh (√|κ| a) sinh (√|κ| b) k` holds. Then
`a² + b² - 2 a b k ≤ c² ≤ ζ_b a² + b² - 2 a b k`. The upper bound is Lemma 18 and Corollary 19
of Zhang and Sra; the lower bound is the comparison with the Euclidean plane. -/
def TrigonometricDistanceBound : Prop :=
  ∀ (κ a b c k : ℝ), κ < 0 → 0 ≤ a → 0 ≤ b → 0 ≤ c → -1 ≤ k → k ≤ 1 →
    Real.cosh (√(-κ) * c) = Real.cosh (√(-κ) * a) * Real.cosh (√(-κ) * b) -
      Real.sinh (√(-κ) * a) * Real.sinh (√(-κ) * b) * k →
    a ^ 2 + b ^ 2 - 2 * a * b * k ≤ c ^ 2 ∧
      c ^ 2 ≤ zeta κ b * a ^ 2 + b ^ 2 - 2 * a * b * k

/-- **Hyperbolic space satisfies the upper cosine inequality** of the core for the curvature
`-1`: `2 ⟪log_x y, log_x p⟫ ≤ ζ_{d(x, p)} d(x, y)² + d(x, p)² - d(y, p)²` with
`ζ_r = r coth r`. -/
def HyperbolicCosineUpper : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], CosineUpper (Hyperbolic V) (-1)

/-- **Hyperbolic space satisfies the lower cosine inequality** of the core for the curvature
`-1`: `d(x, y)² + d(x, p)² - d(y, p)² ≤ 2 ⟪log_x y, log_x p⟫`. -/
def HyperbolicCosineLower : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], CosineLower (Hyperbolic V) (-1)

/-- **Hyperbolic space satisfies the Hessian bound** of the core for the curvature bounds `-1`
and `-1`: if `D` bounds the distance from `p` along the geodesic from `x` to `y`, then
`‖Γ_y^x log_y p - log_x p + ((ζ_D + 1) / 2) log_x y‖ ≤ ((ζ_D - 1) / 2) d(x, y)`. -/
def HyperbolicHessianBound : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
    HessianBound (Hyperbolic V) (-1) (-1)

/-- **The curvature bounds of hyperbolic space.** Hyperbolic space satisfies the three
comparison inequalities for every pair of curvature bounds `κmin ≤ -1 ≤ κmax`. -/
def HyperbolicCurvatureBounds : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (κmin κmax : ℝ),
    κmin ≤ -1 → -1 ≤ κmax → CurvatureBounds (Hyperbolic V) κmin κmax

/-! ### Scaling -/

/-- **The scaled space.** In `Scaled s M` the distance is `s` times the distance of `M`, the
logarithm is `s` times the logarithm of `M`, and the points of geodesics and the transport are
those of `M`. -/
def ScaledSpec : Prop :=
  ∀ {s : ℝ} [Fact (0 < s)] {M : Type u} [MetricSpace M] {T : M → Type v}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    (x y : Scaled s M) (t : ℝ) (a : T x.point),
    dist x y = s * dist x.point y.point ∧ logMap x y = s • logMap x.point y.point ∧
    (geodesic x y t).point = geodesic x.point y.point t ∧
    transport x y a = transport x.point y.point a

/-- **The exponential map of the scaled space**: `exp_x a` is the point `exp_x (a / s)` of
`M`. -/
def ScaledExponential : Prop :=
  ∀ {s : ℝ} [Fact (0 < s)] {M : Type u} [MetricSpace M] {T : M → Type v}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    [HasExpMap M T] (x : Scaled s M) (a : T x.point),
    (expMap x a).point = expMap x.point (s⁻¹ • a)

/-- **The constants of the scaled space**: `ζ` and `δ` for the curvature `κ / s²` at the
distance `r` are `ζ` and `δ` for the curvature `κ` at the distance `r / s`. -/
def ScaledConstants : Prop :=
  ∀ (s κ r : ℝ), 0 < s →
    zeta (κ / s ^ 2) r = zeta κ (r / s) ∧ delta (κ / s ^ 2) r = delta κ (r / s)

/-- **Scaling divides the curvature bounds by `s²`.** Each of the three comparison inequalities
for `M` and the curvature bounds `κmin`, `κmax` gives the same inequality for `Scaled s M` and
the bounds `κmin / s²`, `κmax / s²`. -/
def ScaledCurvature : Prop :=
  ∀ {s : ℝ} [Fact (0 < s)] {M : Type u} [MetricSpace M] {T : M → Type v}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    (κmin κmax : ℝ),
    (CosineUpper M κmin → CosineUpper (Scaled s M) (κmin / s ^ 2)) ∧
    (CosineLower M κmax → CosineLower (Scaled s M) (κmax / s ^ 2)) ∧
    (HessianBound M κmin κmax → HessianBound (Scaled s M) (κmin / s ^ 2) (κmax / s ^ 2)) ∧
    (CurvatureBounds M κmin κmax →
      CurvatureBounds (Scaled s M) (κmin / s ^ 2) (κmax / s ^ 2))

/-- **Hyperbolic space of curvature `-1 / s²`.** The hyperbolic space scaled by `s` satisfies
the three comparison inequalities for all curvature bounds `κmin ≤ -1 / s² ≤ κmax`. -/
def HyperbolicCurvature : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : ℝ) [Fact (0 < s)]
    (κmin κmax : ℝ), κmin ≤ -(1 / s ^ 2) → -(1 / s ^ 2) ≤ κmax →
      CurvatureBounds (Scaled s (Hyperbolic V)) κmin κmax

/-- **A model space for every nonpositive curvature.** For every real inner product space `V`
and every `κ ≤ 0` there is a geodesic space with an exponential map, with the tangent space `V`
at every point, that satisfies the three comparison inequalities for the curvature bounds `κ`
and `κ`. -/
def ExistsModelSpace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (κ : ℝ), κ ≤ 0 →
    ∃ (M : Type u) (_ : MetricSpace M) (_ : GeodesicSpace M (fun _ => V))
      (_ : HasExpMap M (fun _ => V)), CurvatureBounds M κ κ

/-- **Products.** The product of two hyperbolic spaces, of the curvatures `-1 / s²` and
`-1 / s'²`, and the product of a hyperbolic space with a Euclidean space satisfy the three
comparison inequalities for all curvature bounds `κmin`, `κmax` with `κmin` at most the
curvatures of the factors and `κmax ≥ 0`. -/
def HyperbolicProduct : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type v}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (s s' : ℝ) [Fact (0 < s)] [Fact (0 < s')]
    (κmin κmax : ℝ), κmin ≤ -(1 / s ^ 2) → κmin ≤ -(1 / s' ^ 2) → 0 ≤ κmax →
      CurvatureBounds (GProd (Scaled s (Hyperbolic V)) (Scaled s' (Hyperbolic W))) κmin κmax ∧
      CurvatureBounds (GProd (Scaled s (Hyperbolic V)) W) κmin κmax

/-! ### The sphere -/

/-- **The angular distance.** The distance of two points of the sphere is the angle between
their vectors, so `cos d(x, y) = ⟪x, y⟫` and `d(x, y) ≤ π`. -/
def SphereDistance : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Sphere V),
    dist x y = InnerProductGeometry.angle x.vec y.vec ∧
      Real.cos (dist x y) = ⟪x.vec, y.vec⟫ ∧ dist x y ≤ Real.pi

/-- **The logarithm of the sphere.** The logarithm of `y` at `x` is the vector
`(y - cos d · x) / sinc d` with `d = d(x, y)`, which is orthogonal to `x`. If `d < π`, it has
the norm `d` and `y = cos d · x + sinc d · log_x y`. -/
def SphereLogarithm : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Sphere V),
    (x.logVec y : V) = (Real.sinc (dist x y))⁻¹ • (y.vec - Real.cos (dist x y) • x.vec) ∧
    ⟪x.vec, (x.logVec y : V)⟫ = 0 ∧
    (dist x y < Real.pi → ‖x.logVec y‖ = dist x y ∧
      y.vec = Real.cos (dist x y) • x.vec + Real.sinc (dist x y) • (x.logVec y : V))

/-- **The exponential map of the sphere.** For a vector `w` orthogonal to `x`, the point
`exp_x w` is `cos ‖w‖ · x + sinc ‖w‖ · w`. If `‖w‖ ≤ π`, it has distance `‖w‖` from `x`; if
`‖w‖ < π`, its logarithm at `x` is `w`; and `exp_x (log_x y) = y` if `d(x, y) < π`. -/
def SphereExponential : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Sphere V)
    (w : x.tangent),
    (x.expPt w).vec = Real.cos ‖w‖ • x.vec + Real.sinc ‖w‖ • (w : V) ∧
    (‖w‖ ≤ Real.pi → dist x (x.expPt w) = ‖w‖) ∧
    (‖w‖ < Real.pi → x.logVec (x.expPt w) = w) ∧
    (dist x y < Real.pi → x.expPt (x.logVec y) = y)

/-- **Parallel transport on the sphere.** For `d(x, y) < π` the transport from `x` to `y` is
`w ↦ w - (⟪y, w⟫ / (1 + ⟪x, y⟫)) (x + y)` on the tangent space at `x`. It preserves inner
products, the transport from `y` to `x` inverts it, it fixes the tangent vectors orthogonal to
`y`, and it takes `log_x y` to `-log_y x`. -/
def SphereTransport : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : Sphere V)
    (h : dist x y < Real.pi) (h' : dist y x < Real.pi),
    (∀ w : x.tangent, (Sphere.parallel h w : V) =
      (w : V) - (⟪y.vec, (w : V)⟫ / (1 + ⟪x.vec, y.vec⟫)) • (x.vec + y.vec)) ∧
    (∀ v w : x.tangent, ⟪Sphere.parallel h v, Sphere.parallel h w⟫ = ⟪v, w⟫) ∧
    (∀ w : x.tangent, Sphere.parallel h' (Sphere.parallel h w) = w) ∧
    (∀ w : x.tangent, ⟪y.vec, (w : V)⟫ = 0 → (Sphere.parallel h w : V) = w) ∧
    Sphere.parallel h (x.logVec y) = -y.logVec x

/-- **Caps as geodesic spaces.** In the cap of radius `r < π / 2` around `c`, the distance is
that of the sphere and at most `2 r`, the logarithm is that of the sphere, the transport is
the parallel transport, and for `t ∈ [0, 1]` the point of the geodesic from `x` to `y` is
`exp_x (t log_x y)`; for `x ≠ y` it is `(sin ((1 - t) d) / sin d) x + (sin (t d) / sin d) y`
with `d = d(x, y)`. -/
def CapGeodesic : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (x y : c.Cap r hr),
    dist x y = dist x.point y.point ∧ dist x y ≤ 2 * r ∧
    logMap x y = x.point.logVec y.point ∧
    (∀ w : x.point.tangent, (transport x y w : V) =
      (w : V) - (⟪y.point.vec, (w : V)⟫ / (1 + ⟪x.point.vec, y.point.vec⟫)) •
        (x.point.vec + y.point.vec)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (geodesic x y t).point = x.point.expPt (t • logMap x y) ∧
      (0 < dist x y → (geodesic x y t).point.vec =
        (Real.sin ((1 - t) * dist x y) / Real.sin (dist x y)) • x.point.vec +
          (Real.sin (t * dist x y) / Real.sin (dist x y)) • y.point.vec)

/-- **The logarithms of a cap.** A tangent vector `w` at a point `x` of the cap is the logarithm
of a point of the cap if and only if `‖w‖ < π` and `exp_x w` lies in the cap. Consequently, if
the tangent space at a point is not zero, the cap has no exponential map in the sense of the
core. -/
def CapLogarithms : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (x : c.Cap r hr) (w : x.point.tangent),
    ((∃ y : c.Cap r hr, logMap x y = w) ↔
      ‖w‖ < Real.pi ∧ dist (x.point.expPt w) c ≤ r) ∧
    (w ≠ 0 → ¬Nonempty (HasExpMap (c.Cap r hr) (fun z => z.point.tangent)))

/-- **The spherical law of cosines.** For three points of a cap,
`cos d(y, p) = cos d(x, y) cos d(x, p) + sinc d(x, y) sinc d(x, p) ⟪log_x y, log_x p⟫`. -/
def SphereLawOfCosines : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (x y p : c.Cap r hr),
    Real.cos (dist y p) = Real.cos (dist x y) * Real.cos (dist x p) +
      Real.sinc (dist x y) * Real.sinc (dist x p) * ⟪logMap x y, logMap x p⟫

/-- **The comparison inequalities for a cap.** If `D < π` bounds the distance from `p` to the
points of the geodesic from `x` to `y`, then
`D cot D · d(x, y)² + d(x, p)² - d(y, p)² ≤ 2 ⟪log_x y, log_x p⟫ ≤ d(x, y)² + d(x, p)² - d(y, p)²`
and `‖Γ_y^x log_y p - log_x p + ((1 + D cot D) / 2) log_x y‖ ≤ ((1 - D cot D) / 2) d(x, y)`.
Here `xcot D = D cot D`, with the value `1` at `0`. -/
def CapComparison : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (x y p : c.Cap r hr) (D : ℝ),
    (∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) → D < Real.pi →
      (xcot D * dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2 ≤ 2 * ⟪logMap x y, logMap x p⟫ ∧
        2 * ⟪logMap x y, logMap x p⟫ ≤ dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2) ∧
      ‖transport y x (logMap y p) - logMap x p + ((1 + xcot D) / 2) • logMap x y‖ ≤
        (1 - xcot D) / 2 * dist x y

/-- **The curvature bounds of caps.** A cap of radius below `π / 2` satisfies the three
comparison inequalities of the core for every pair of curvature bounds `κmin ≤ 1 ≤ κmax`. -/
def CapCurvatureBounds : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (κmin κmax : ℝ), κmin ≤ 1 → 1 ≤ κmax →
      CurvatureBounds (c.Cap r hr) κmin κmax

/-- **Balls in a cap.** In a cap, the points within distance `ρ < π / 2` of a point form a
geodesically convex set. -/
def CapBalls : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (p : c.Cap r hr) (ρ : ℝ), ρ < Real.pi / 2 →
      GConvexSet {x : c.Cap r hr | dist x p ≤ ρ}

/-- **Caps of every positive curvature.** A cap scaled by `s > 0` satisfies the three comparison
inequalities for all curvature bounds `κmin ≤ 1 / s² ≤ κmax`. -/
def SphericalCurvature : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (s : ℝ) [Fact (0 < s)] (κmin κmax : ℝ),
    κmin ≤ 1 / s ^ 2 → 1 / s ^ 2 ≤ κmax →
      CurvatureBounds (Scaled s (c.Cap r hr)) κmin κmax

/-- **Products of positive and negative curvature.** The product of a cap scaled by `s` with the
hyperbolic space over `W` scaled by `s'` satisfies the three comparison inequalities for all
curvature bounds `κmin ≤ -1 / s'²` and `κmax ≥ 1 / s²`. -/
def MixedProduct : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type v}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (s s' : ℝ) [Fact (0 < s)] [Fact (0 < s')] (κmin κmax : ℝ),
    κmin ≤ -(1 / s' ^ 2) → 1 / s ^ 2 ≤ κmax →
      CurvatureBounds (GProd (Scaled s (c.Cap r hr)) (Scaled s' (Hyperbolic W))) κmin κmax

end Lemmata.ConstantCurvature
