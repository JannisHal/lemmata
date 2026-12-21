module

public import Lemmata.RiemannianStronglyConvexSets.Defs

@[expose] public section

/-!
# Statements: strong convexity of sets in Riemannian manifolds

The results on strongly convex sets in geodesic spaces, the Riemannian Frank–Wolfe algorithm,
and the linear minimization oracle over spherical caps, as propositions; `Main.lean` proves
them.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian Lemmata.ConstantCurvature
open scoped RealInnerProductSpace

universe u v

/-! ### Strongly convex sets in inner product spaces -/

/-- **Proposition 3.1.** A strongly convex set satisfies the scaling inequality with the same
modulus `α ≥ 0`. For a closed convex set in a complete inner product space and `α > 0`, the
two are equivalent. -/
def StrongConvexityScaling : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Set E) (α : ℝ),
    (0 ≤ α → EuclidStronglyConvex K α → EuclidScaling K α) ∧
    (CompleteSpace E → 0 < α → Convex ℝ K → IsClosed K →
      (EuclidStronglyConvex K α ↔ EuclidScaling K α))

/-! ### Relations between the notions -/

/-- **Proposition 4.1.** A Riemannian `α`-strongly convex set satisfies the Riemannian scaling
inequality with the modulus `α`. -/
def RiemannianScaling : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (C : Set M) (α : ℝ),
    0 ≤ α → RiemannianStronglyConvex C α → ScalingInequality C α

/-- **Proposition 4.2, without a curvature assumption.** If `l ‖log‖ ≤ d ≤ L ‖log‖` with
`l, L > 0`, a Riemannian `α`-strongly convex set is geodesically `α l / L²`-strongly convex with
respect to `d`, in every geodesic space. -/
def RiemannianGeodesic : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (C : Set M) (α : ℝ) (d : M → M → ℝ)
    (l L : ℝ), 0 ≤ α → 0 < l → 0 < L → DistanceEquivalence d l L →
      RiemannianStronglyConvex C α → GeodesicStronglyConvex d C (α * l / L ^ 2)

/-- **Proposition 4.3.** If `l ‖log‖ ≤ d ≤ L ‖log‖`, a double geodesically `α`-strongly convex set
is geodesically `l α`-strongly convex (for `l > 0`), and, in a space with an exponential map, a
geodesically `α`-strongly convex set is double geodesically `α / L`-strongly convex (for
`L > 0`). -/
def GeodesicDouble : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (C : Set M) (α : ℝ) (d : M → M → ℝ)
    (l L : ℝ), DistanceEquivalence d l L →
      (0 < l → DoubleGeodesicStronglyConvex d C α → GeodesicStronglyConvex d C (l * α)) ∧
      (∀ [HasExpMap M T], 0 < L → GeodesicStronglyConvex d C α →
        DoubleGeodesicStronglyConvex d C (α / L))

/-- **Without an exponential map the first part of Proposition 4.3 fails.** In a cap of the
sphere with two distinct points `x`, `y`, the whole cap is geodesically `α`-strongly convex for
every `α`, but not double geodesically `α`-strongly convex when `α d(x, y)² ≥ 4 π`. -/
def CapNeedsExpMap : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (x y : c.Cap r hr) (α : ℝ), x ≠ y → 4 * Real.pi ≤ α * dist x y ^ 2 →
      GeodesicStronglyConvex dist (Set.univ : Set (c.Cap r hr)) α ∧
        ¬DoubleGeodesicStronglyConvex dist (Set.univ : Set (c.Cap r hr)) α

/-! ### Sublevel sets -/

/-- **Lemma 5.1 fails for a constrained minimizer.** On `[0, 1]`, `f(x) = x` is convex and
`L`-smooth for every `L ≥ 0` and minimized at `0`, but `‖∇f(0)‖ = 1 > √(2 L (f(0) - f(0)))`. -/
def ConstrainedMinimizerFails : Prop :=
  ∀ L : ℝ, 0 ≤ L →
    GSmoothOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x) (fun _ => (1 : ℝ)) L ∧
    GConvexOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x) (fun _ => (1 : ℝ)) ∧
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ y ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ y) ∧
    √(2 * L * (0 - 0)) < ‖(1 : ℝ)‖

/-- **Lemma 5.1 fails for a distance other than that of the space.** On the real line with
`d(x, y) = 2 |x - y|`, `x² / 2` is smooth with respect to `d` with `L = 1/4` and minimized at
`0`, but its gradient at `1` exceeds `√(2 L (f(1) - f(0))) = 1/2`. -/
def DistanceFactorFails : Prop :=
  DistanceEquivalence (fun x y : ℝ => 2 * dist x y) 2 2 ∧
  GSmoothWrt (fun x y : ℝ => 2 * dist x y) Set.univ (fun x : ℝ => x ^ 2 / 2) (fun x => x)
    (1 / 4) ∧
  (∀ y : ℝ, (0 : ℝ) ^ 2 / 2 ≤ y ^ 2 / 2) ∧
  √(2 * (1 / 4) * ((1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2)) < ‖(1 : ℝ)‖

/-- **The gradient bound** (Lemma 5.1, corrected). In a space with an exponential map, if
`l ‖log‖ ≤ d ≤ L₀ ‖log‖` with `l ≥ 0`, `L₀ > 0`, `f` is `L`-smooth with respect to `d` on the whole
space and `m ≤ f`, then `‖grad x‖² ≤ 2 L L₀² (f(x) - m)`. -/
def GradientBound : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (d : M → M → ℝ)
    (l L₀ : ℝ) (f : M → ℝ) (grad : ∀ x, T x) (L m : ℝ), DistanceEquivalence d l L₀ → 0 ≤ l →
      0 < L₀ → 0 < L → GSmoothWrt d Set.univ f grad L → (∀ y, m ≤ f y) →
        ∀ x, ‖grad x‖ ^ 2 ≤ 2 * L * L₀ ^ 2 * (f x - m)

/-- **Sublevel sets are geodesically strongly convex** (Theorem 5.2, corrected). Let
`Q = {x | f(x) ≤ f* + s}`, `s > 0`, `α = μ / (4 K √s)`. If `d ≥ l ‖log‖` with `l > 0`, `f` is
`μ`-strongly convex with respect to `d` along geodesics of `Q` and at least `f*` on `Q`,
`‖grad x‖ ≤ 2 l K √(f(x) - f*)` on `Q`, and `f` is `L`-smooth with respect to `d`, `L ≤ 2 K²`,
from the points of `Q` to the points of a set `N` that contains the balls
`{z | d(γ_{xy}(t), z) ≤ α t (1 - t) d(x, y)²}` for `x, y ∈ Q`, then `Q` is geodesically
`α`-strongly convex with respect to `d`. -/
def SublevelStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (d : M → M → ℝ) (l L₀ : ℝ)
    (f : M → ℝ) (grad : ∀ x, T x) (fstar s μ L K : ℝ) (N : Set M),
    DistanceEquivalence d l L₀ → 0 < l → 0 < s → 0 < K → L ≤ 2 * K ^ 2 → 0 ≤ μ →
    StronglyConvexWrt d {x | f x ≤ fstar + s} f μ →
    (∀ x, f x ≤ fstar + s → fstar ≤ f x) →
    (∀ x, f x ≤ fstar + s → ‖grad x‖ ≤ 2 * l * K * √(f x - fstar)) →
    (∀ x, f x ≤ fstar + s → ∀ z ∈ N, f z ≤ f x + ⟪grad x, logMap x z⟫ + L / 2 * d x z ^ 2) →
    (∀ x y, f x ≤ fstar + s → f y ≤ fstar + s → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      d (geodesic x y t) z ≤ μ / (4 * K * √s) * (t * (1 - t)) * d x y ^ 2 → z ∈ N) →
    GeodesicStronglyConvex d {x | f x ≤ fstar + s} (μ / (4 * K * √s))

/-- **Theorem 5.2 with the distance of the space.** In a space with an exponential map, if `f` is
`L`-smooth on the whole space, `f* ≤ f` and `f` is `μ`-strongly convex along geodesics of
`Q = {x | f(x) ≤ f* + s}`, then `Q` is geodesically strongly convex with the modulus
`μ / (2 √(2 s L))` of the paper. -/
def SublevelGeodesicStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (f : M → ℝ)
    (grad : ∀ x, T x) (fstar s μ L : ℝ), 0 < s → 0 < L → 0 ≤ μ → GSmoothOn Set.univ f grad L →
      StronglyGeodesicallyConvexOn {x | f x ≤ fstar + s} f μ → (∀ y, fstar ≤ f y) →
        GeodesicStronglyConvex dist {x | f x ≤ fstar + s} (μ / (2 * √(2 * s * L)))

/-- **Balls in a cap of the sphere.** The ball of radius `ρ ∈ (0, π/2)` around a point of a cap is
geodesically `cot ρ / 2`-strongly convex with respect to the angular distance. -/
def SphereBallsStronglyConvex : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Sphere V) (r : ℝ)
    (hr : r < Real.pi / 2) (p : c.Cap r hr) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
      GeodesicStronglyConvex dist {x : c.Cap r hr | dist x p ≤ ρ} (Real.cot ρ / 2)

/-- **Balls in hyperbolic space.** The ball of radius `ρ > 0` around a point of hyperbolic space is
geodesically `1 / (2 ρ √ζ_{3ρ/2})`-strongly convex, with `ζ_r = r coth r`. -/
def HyperbolicBallsStronglyConvex : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : Hyperbolic V) (ρ : ℝ),
    0 < ρ → GeodesicStronglyConvex dist {x : Hyperbolic V | dist x p ≤ ρ}
      (1 / (2 * ρ * √(zeta (-1) (3 * ρ / 2))))

/-! ### The double exponential map -/

/-- **Proposition 6.3 for every `t`.** If `C` is double geodesically `α`-strongly convex,
`x ∈ C` and `v ∈ C` maximizes `⟪w, log_x ·⟫` on `C`, then for `t ∈ [0, 1]` and
`ρ = α t (1 - t) d(x, v)²`,
`ρ ‖w‖ + ⟪w, R_x(t log_x v, (ρ / ‖w‖) w)⟫ ≤ (1 - t) ⟪w, log_x v⟫`. -/
def DoubleScaling : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (d : M → M → ℝ)
    (C : Set M) (α : ℝ) (x : M) (w : T x) (v : M) (t : ℝ),
    DoubleGeodesicStronglyConvex d C α → 0 ≤ α → x ∈ C → v ∈ C →
    (∀ z ∈ C, ⟪w, logMap x z⟫ ≤ ⟪w, logMap x v⟫) → t ∈ Set.Icc (0 : ℝ) 1 →
      α * (t * (1 - t)) * d x v ^ 2 * ‖w‖ +
          ⟪w, residual x (t • logMap x v) ((α * (t * (1 - t)) * d x v ^ 2 / ‖w‖) • w)⟫ ≤
        (1 - t) * ⟪w, logMap x v⟫

/-- **Proposition 6.3 with the constants of its proof.** For a symmetric `d`, a double
geodesically `α`-strongly convex set satisfies the approximate scaling inequality with the
modulus `α / 2` and the residual `2 R_x((1/2) log_x v, (α d(x, v)² / (4 ‖w‖)) w)`. -/
def DoubleApprox : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (d : M → M → ℝ)
    (C : Set M) (α : ℝ), (∀ a b, d a b = d b a) → DoubleGeodesicStronglyConvex d C α → 0 ≤ α →
      ApproxScalingInequality d C (α / 2) (fun x w v =>
        (2 : ℝ) • residual x ((1 / 2 : ℝ) • logMap x v) ((α / 4 * d x v ^ 2 / ‖w‖) • w))

/-- **The growth condition of Theorem 7.2 implies cubic growth.** If
`‖R_x(u, w)‖ ≤ C max(‖u‖² ‖w‖, ‖w‖² ‖u‖)` for all tangent vectors at the points of `C`, with
`C ≥ 0`, then the residual grows cubically with the constant `C` at the vectors that occur. -/
def ResidualGrowthOfMax : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (d : M → M → ℝ)
    (C : Set M) (α Cr : ℝ), 0 ≤ Cr →
    (∀ x ∈ C, ∀ u w : T x, ‖residual x u w‖ ≤ Cr * max (‖u‖ ^ 2 * ‖w‖) (‖w‖ ^ 2 * ‖u‖)) →
      ResidualGrowth d C α Cr

/-- **Proposition 6.3 in the limit `t → 1`.** If `C` is double geodesically `α`-strongly convex
and its residual grows cubically with the constant `C_R`, then
`⟪w, log_x v⟫ ≥ α ‖w‖ d(x, v)² (1 - C_R ‖log_x v‖²)` for every maximizer `v` of `⟪w, log_x ·⟫`
on `C` and `x ∈ C`. -/
def DoubleScalingLimit : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (d : M → M → ℝ)
    (C : Set M) (α Cr : ℝ) (x : M) (w : T x) (v : M),
    DoubleGeodesicStronglyConvex d C α → 0 ≤ α → ResidualGrowth d C α Cr → x ∈ C → v ∈ C →
    (∀ z ∈ C, ⟪w, logMap x z⟫ ≤ ⟪w, logMap x v⟫) →
      α * ‖w‖ * d x v ^ 2 * (1 - Cr * ‖logMap x v‖ ^ 2) ≤ ⟪w, logMap x v⟫

/-- **Proposition A.1, with the full modulus.** If the residual vanishes at the points of `C`, a
double geodesically `α`-strongly convex set (with respect to the distance of the space)
satisfies the Riemannian scaling inequality with the modulus `α`. -/
def FlatScaling : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (C : Set M) (α : ℝ),
    DoubleGeodesicStronglyConvex dist C α → 0 ≤ α → (∀ x ∈ C, ∀ u w : T x, residual x u w = 0) →
      ScalingInequality C α

/-! ### The Riemannian Frank–Wolfe algorithm -/

/-- **Theorem 7.1.** If `C` is geodesically convex, `f` is convex and `L`-smooth on `C`, `x*`
minimizes `f` on `C`, `‖grad‖ ≥ c` on `C` and `C` satisfies the Riemannian scaling inequality
with `α`, then along every run of the Riemannian Frank–Wolfe algorithm from a point of `C`,
`f(x_n) - f(x*) ≤ max (1/2) (1 - α c / (2 L))ⁿ (f(x_0) - f(x*))`. -/
def RFWLinear : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (C : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (L α c : ℝ) (xstar : M) (x : ℕ → M),
    GConvexSet C → GConvexOn C f grad → GSmoothOn C f grad L → 0 < L → 0 ≤ α → 0 ≤ c →
    (∀ y ∈ C, c ≤ ‖grad y‖) → ScalingInequality C α → xstar ∈ C → (∀ y ∈ C, f xstar ≤ f y) →
    x 0 ∈ C → (∀ n, ∃ v, IsRFWStep C grad L (x n) v (x (n + 1))) →
      ∀ n, x n ∈ C ∧
        f (x n) - f xstar ≤ max (1 / 2) (1 - α * c / (2 * L)) ^ n * (f (x 0) - f xstar)

/-- **Theorem 7.2, repaired.** If `C` is geodesically convex and double geodesically
`α`-strongly convex with respect to the distance of the space, its residual grows cubically
with the constant `C_R`, `f` is convex and `L`-smooth on `C`, `x*` minimizes `f` on `C`,
`‖grad‖ ≥ c` on `C`, and every step of the run has `C_R d(x_n, v_n)² ≤ η ≤ 1`, then
`f(x_n) - f(x*) ≤ max (1/2) (1 - (1 - η) α c / (2 L))ⁿ (f(x_0) - f(x*))`. -/
def RFWDoubleLinear : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (C : Set M)
    (f : M → ℝ) (grad : ∀ x, T x) (L α c Cr η : ℝ) (xstar : M) (x : ℕ → M),
    GConvexSet C → GConvexOn C f grad → GSmoothOn C f grad L → 0 < L → 0 ≤ α → 0 ≤ c →
    (∀ y ∈ C, c ≤ ‖grad y‖) → DoubleGeodesicStronglyConvex dist C α →
    ResidualGrowth dist C α Cr → xstar ∈ C → (∀ y ∈ C, f xstar ≤ f y) → η ≤ 1 → x 0 ∈ C →
    (∀ n, ∃ v, IsRFWStep C grad L (x n) v (x (n + 1)) ∧ Cr * dist (x n) v ^ 2 ≤ η) →
      ∀ n, x n ∈ C ∧ f (x n) - f xstar ≤
        max (1 / 2) (1 - (1 - η) * α * c / (2 * L)) ^ n * (f (x 0) - f xstar)

/-! ### Oracle answers and minimizers on compact sets -/

/-- **Minimizers exist on compact sets.** A convex `L`-smooth function attains its minimum on
a nonempty compact set. -/
def MinimizerExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (C : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (L : ℝ), IsCompact C → C.Nonempty → GConvexOn C f grad →
    GSmoothOn C f grad L → ∃ xstar ∈ C, ∀ y ∈ C, f xstar ≤ f y

/-- **Oracle answers and Frank–Wolfe steps exist on compact sets.** If the logarithm at `x` is
continuous on the nonempty compact set `C`, then for every tangent vector `w` some `v ∈ C`
minimizes `⟪w, log_x ·⟫` on `C`, and there is a Frank–Wolfe step from `x`. -/
def OracleExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (C : Set M) (grad : ∀ x, T x)
    (L : ℝ) (x : M), IsCompact C → C.Nonempty → ContinuousOn (logMap x) C →
      (∀ w : T x, ∃ v ∈ C, ∀ z ∈ C, ⟪w, logMap x v⟫ ≤ ⟪w, logMap x z⟫) ∧
        ∃ v x', IsRFWStep C grad L x v x'

/-- **Runs exist on compact sets.** If the logarithm at every point is continuous on the
nonempty compact set `C`, there is a run of Frank–Wolfe steps from every point. -/
def RFWRunExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (C : Set M) (grad : ∀ x, T x)
    (L : ℝ) (x₀ : M), IsCompact C → C.Nonempty → (∀ x, ContinuousOn (logMap x) C) →
      ∃ x : ℕ → M, x 0 = x₀ ∧ ∀ n, ∃ v, IsRFWStep C grad L (x n) v (x (n + 1))

/-- **In nonpositive curvature the logarithm is continuous.** Under the lower cosine
inequality with `κ ≤ 0`, the logarithm at every point is continuous. -/
def LogContinuousNonpos : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ) (x : M), CosineLower M κ →
    κ ≤ 0 → Continuous (logMap x)

/-- **Theorem 7.1 on compact sets.** Let `C` be nonempty, compact and geodesically convex and
let the logarithm at every point be continuous on `C`. Under the other hypotheses of Theorem
7.1, `f` has a minimizer `x*` on `C`, a run of Frank–Wolfe steps exists from every point of `C`,
and `f(x_n) - f(x*) ≤ max (1/2) (1 - α c / (2 L))ⁿ (f(x_0) - f(x*))`. -/
def RFWLinearCompact : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (C : Set M) (f : M → ℝ)
    (grad : ∀ x, T x) (L α c : ℝ) (x₀ : M), IsCompact C → C.Nonempty → GConvexSet C →
    GConvexOn C f grad → GSmoothOn C f grad L → 0 < L → 0 ≤ α → 0 ≤ c →
    (∀ y ∈ C, c ≤ ‖grad y‖) → ScalingInequality C α → (∀ x, ContinuousOn (logMap x) C) →
    x₀ ∈ C → ∃ xstar ∈ C, (∀ y ∈ C, f xstar ≤ f y) ∧ ∃ x : ℕ → M, x 0 = x₀ ∧
      (∀ n, ∃ v, IsRFWStep C grad L (x n) v (x (n + 1))) ∧
      ∀ n, f (x n) - f xstar ≤ max (1 / 2) (1 - α * c / (2 * L)) ^ n * (f x₀ - f xstar)

/-- **On the sphere the residual does not vanish for long vectors.** For a tangent vector `w` at
`x` with `‖w‖ = 2 π`, `exp_x 0 = x`, the transport from `x` to `x` fixes `w`, `exp_x w = x` and
`log_x x = 0`, so `R_x(0, w) = -w ≠ 0`, while `max(‖0‖² ‖w‖, ‖w‖² ‖0‖) = 0`. -/
def SphereResidual : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : Sphere V) (w : x.tangent),
    ‖w‖ = 2 * Real.pi →
      x.expPt 0 = x ∧ (∀ h : dist x x < Real.pi, Sphere.parallel h w = w) ∧ x.expPt w = x ∧
        x.logVec x = 0

/-! ### Linear minimization over a spherical cap -/

/-- **The printed exit time of Proposition 9.3 is wrong.** At the center `x₀` of the cap of radius
`π/3`, for a unit tangent vector `p`, it gives `π/2`; the great circle in the direction `p` is at
distance `π/2` from `x₀` at that time and at distance `π/3` at time `π/3`. -/
def PrintedExitFails : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x₀ : Sphere V) (p : x₀.tangent),
    ‖p‖ = 1 → printedExitTime x₀ x₀ p (Real.pi / 3) = Real.pi / 2 ∧
      dist (x₀.expPt ((Real.pi / 2) • p)) x₀ = Real.pi / 2 ∧
      dist (x₀.expPt ((Real.pi / 3) • p)) x₀ = Real.pi / 3

/-- **The exit time from a cap** (Proposition 9.3, corrected). For `x` in the cap of radius
`r < π/2` around `x₀` and a unit tangent vector `p` at `x`, the exit time `α*` lies in `[0, π)`,
`exp_x(α* p)` is at distance `r` from `x₀`, the points `exp_x(α p)` with `0 ≤ α ≤ α*` are in the cap
and those with `α* < α < π` are not. -/
def ExitTime : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x x₀ : Sphere V)
    (p : x.tangent) (r : ℝ), ‖p‖ = 1 → r < Real.pi / 2 → dist x x₀ ≤ r →
      0 ≤ exitTime x x₀ p r ∧ exitTime x x₀ p r < Real.pi ∧
      dist (x.expPt (exitTime x x₀ p r • p)) x₀ = r ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (exitTime x x₀ p r), dist (x.expPt (α • p)) x₀ ≤ r) ∧
      ∀ α ∈ Set.Ioo (exitTime x x₀ p r) Real.pi, r < dist (x.expPt (α • p)) x₀

/-- **Theorem 9.1 and Proposition 9.2 on the sphere.** For `x` in the cap of radius `r < π/2`
around `x₀` and a tangent vector `v ≠ 0` at `x`, not a multiple of `log_x x₀` unless `x = x₀`:
for every point `z` of the cap there is a unit vector `p` in the span of `log_x x₀` and `v` with
`α*(p) ⟪v, p⟫ ≤ ⟪v, log_x z⟫`; the point `exp_x(α*(p) p)` lies on the boundary of the cap. -/
def LMOPlane : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x x₀ : Sphere V) (r : ℝ)
    (v : x.tangent) (z : Sphere V), r < Real.pi / 2 → dist x x₀ ≤ r → v ≠ 0 →
    (x = x₀ ∨ ∀ c : ℝ, (v : V) ≠ c • (x.logVec x₀ : V)) → dist z x₀ ≤ r →
      ∃ p : x.tangent, ‖p‖ = 1 ∧ (p : V) ∈ Submodule.span ℝ {(x.logVec x₀ : V), (v : V)} ∧
        exitTime x x₀ p r * ⟪(v : V), (p : V)⟫ ≤ ⟪(v : V), (x.logVec z : V)⟫

/-! ### Theorem 9.1 in all cases and in hyperbolic space -/

/-- **Theorem 9.1 and Proposition 9.2 on the sphere, in all cases.** For `x` in the cap of
radius `r < π/2` around `x₀` and a tangent vector `v ≠ 0` at `x`, for every point `z` of the cap
there is a unit vector `p` in the span of `log_x x₀` and `v` with
`α*(p) ⟪v, p⟫ ≤ ⟪v, log_x z⟫`. -/
def LMOCap : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x x₀ : Sphere V) (r : ℝ)
    (v : x.tangent) (z : Sphere V), r < Real.pi / 2 → dist x x₀ ≤ r → v ≠ 0 → dist z x₀ ≤ r →
      ∃ p : x.tangent, ‖p‖ = 1 ∧ (p : V) ∈ Submodule.span ℝ {(x.logVec x₀ : V), (v : V)} ∧
        exitTime x x₀ p r * ⟪(v : V), (p : V)⟫ ≤ ⟪(v : V), (x.logVec z : V)⟫

/-- **The exit time from a ball of hyperbolic space** (Proposition 9.3 in hyperbolic space).
For `d(x, x₀) ≤ r` and a unit vector `p`, the exit time `α*` is nonnegative, `exp_x(α* p)` is at
distance `r` from `x₀`, the points `exp_x(α p)` with `0 ≤ α ≤ α*` lie in the ball and those
with `α > α*` do not. -/
def HypExitTime : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (x x₀ : Hyperbolic W) (p : W)
    (r : ℝ), ‖p‖ = 1 → dist x x₀ ≤ r →
      0 ≤ hypExitTime x x₀ p r ∧ dist (expMap x (hypExitTime x x₀ p r • p)) x₀ = r ∧
        (∀ α ∈ Set.Icc (0 : ℝ) (hypExitTime x x₀ p r), dist (expMap x (α • p)) x₀ ≤ r) ∧
        ∀ α, hypExitTime x x₀ p r < α → r < dist (expMap x (α • p)) x₀

/-- **Theorem 9.1 and Proposition 9.2 in hyperbolic space.** For `x` in the closed ball of
radius `r` around `x₀` and a tangent vector `v ≠ 0` at `x`, for every point `z` of the ball there
is a unit vector `p` in the span of `log_x x₀` and `v` with `α*(p) ⟪v, p⟫ ≤ ⟪v, log_x z⟫`. -/
def HypLMO : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (x x₀ : Hyperbolic W) (r : ℝ)
    (v : W) (z : Hyperbolic W), dist x x₀ ≤ r → v ≠ 0 → dist z x₀ ≤ r →
      ∃ p : W, ‖p‖ = 1 ∧ p ∈ Submodule.span ℝ {logMap x x₀, v} ∧
        hypExitTime x x₀ p r * ⟪v, p⟫ ≤ ⟪v, logMap x z⟫

end Lemmata.RiemannianStronglyConvexSets
