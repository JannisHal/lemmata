module

public import Lemmata.RiemannianOptimism.Defs
public import Lemmata.ConstantCurvature.Main

@[expose] public section

/-!
# Riemannian implicit optimism: the results, as statements without proofs

The setting of all statements: a geodesic space `M` with the upper cosine inequality for a
lower curvature bound `κmin` and the lower cosine inequality for an upper curvature bound
`κmax ≤ 0`, a geodesically convex set `X`, losses `ℓ t` with gradients `g t` and hints `h t` with
gradients `gh t`. The statements with inexact updates also use the Hessian bound. Rounds are
counted from zero. Numbers of theorems are those of the paper.

For min-max problems there are two such spaces `M` and `N` with sets `X` and `Y`, a function
`f : M → N → ℝ` and its partial gradients `gx` and `gy`. The last statement is about products
of hyperbolic spaces and has no hypothesis on the geometry.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open Lemmata.RiemannianGD (IsCompositeStep)
open Lemmata.ConstantCurvature (Scaled Hyperbolic)
open scoped RealInnerProductSpace
open Finset

universe u v u' v'

/-! ### Proximal points -/

/-- **The optimality condition of a proximal point, with the gradient.** If `q` is a proximal
point of `x` over a geodesically convex set `X` for a smooth function `h` with the gradient
`gh`, then `η⁻¹ ⟪logMap q x, logMap q y⟫ ≤ ⟪gh q, logMap q y⟫` for all `y ∈ X`. -/
def ProxOptimalityGradient : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (X : Set M) (h : M → ℝ) (gh : ∀ x, T x) (L η : ℝ) (x q y : M), GConvexSet X →
      GSmoothOn X h gh L → 0 < η → IsProximalPoint X h η x q → y ∈ X →
      η⁻¹ * ⟪logMap q x, logMap q y⟫ ≤ ⟪gh q, logMap q y⟫

/-- **Accuracy in value gives accuracy in distance.** Let `p` be a proximal point of `z` over
`X` for a geodesically convex function `f`. If `a ∈ X` and the value of the proximal problem at
`a` exceeds the minimal value by at most `ε d(z, p)²`, then `d(a, p)² ≤ 2 η ε d(z, p)²`. -/
def ProxAccuracy : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (η ε : ℝ) (z p a : M), GConvexSet X → GeodesicallyConvexOn X f →
      0 < η → IsProximalPoint X f η z p → a ∈ X →
      f a + dist a z ^ 2 / (2 * η) ≤ f p + dist p z ^ 2 / (2 * η) + ε * dist z p ^ 2 →
      dist a p ^ 2 ≤ 2 * η * ε * dist z p ^ 2

/-! ### Exact updates -/

/-- **One step of RIOD with exact updates.** Let `a` and `b` be proximal points of `x` over `X`
for the hint `h` and for the loss `ℓ`, where `ℓ` is strongly convex with modulus `μ ≥ 0` and `h`
is smooth. Then for every `u ∈ X`,
`ℓ(a) - ℓ(u) ≤ ⟪g(a) - gh(a), -logMap a b⟫
  + (d(x, u)² - (1 + μ η) d(b, u)² - d(a, b)² - d(a, x)²) / (2 η)`, and
`ℓ(a) - ℓ(u) ≤ (η/2) ‖g(a) - gh(a)‖² + (d(x, u)² - (1 + μ η) d(b, u)² - d(a, x)²) / (2 η)`. -/
def RIODStepExact : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (ℓ h : M → ℝ) (g gh : ∀ x, T x) (μ Lh η : ℝ) (x a b u : M), GConvexSet X →
      0 < η → 0 ≤ μ → StronglyGConvexOn X ℓ g μ → GSmoothOn X h gh Lh →
      IsProximalPoint X h η x a → IsProximalPoint X ℓ η x b → u ∈ X →
      ℓ a - ℓ u ≤ ⟪g a - gh a, -logMap a b⟫ +
          1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist b u ^ 2 - dist a b ^ 2 -
            dist a x ^ 2) ∧
        ℓ a - ℓ u ≤ η / 2 * ‖g a - gh a‖ ^ 2 +
          1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist b u ^ 2 - dist a x ^ 2)

/-- **The regret of RIOD with exact updates.** For a run with exact updates and every `u ∈ X`,
`∑_{t < N} (ℓ_t(a_t) - ℓ_t(u)) + (μ/2) ∑_{t < N} d(x_{t+1}, u)²
  ≤ d(x_0, u)² / (2 η) + (η/2) ∑_{t < N} ‖g_t(a_t) - gh_t(a_t)‖²`. -/
def RIODExactRegret : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (μ η : ℝ) (Lh : ℕ → ℝ)
      (x a : ℕ → M) (u : M), GConvexSet X → 0 < η → 0 ≤ μ →
      (∀ t, StronglyGConvexOn X (ℓ t) (g t) μ) → (∀ t, GSmoothOn X (h t) (gh t) (Lh t)) →
      IsExactRIODRun X ℓ h η x a → u ∈ X →
      ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t u) +
          μ / 2 * ∑ t ∈ range N, dist (x (t + 1)) u ^ 2 ≤
        dist (x 0) u ^ 2 / (2 * η) + η / 2 * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2

/-- **The dynamic regret of RIOD with exact updates.** For a run with exact updates in a set of
diameter at most `D` and comparators `u_t ∈ X`,
`∑_{t < N} (ℓ_t(a_t) - ℓ_t(u_t)) + (μ/2) ∑_{t < N} d(x_{t+1}, u_t)²
  ≤ (d(x_0, u_0)² + 2 D ∑_{t < N - 1} d(u_t, u_{t+1})) / (2 η)
    + (η/2) ∑_{t < N} ‖g_t(a_t) - gh_t(a_t)‖²`. -/
def RIODExactDynamic : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (D : ℝ) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (μ η : ℝ) (Lh : ℕ → ℝ)
      (x a u : ℕ → M), GConvexSet X → (∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D) → 0 < η → 0 ≤ μ →
      (∀ t, StronglyGConvexOn X (ℓ t) (g t) μ) → (∀ t, GSmoothOn X (h t) (gh t) (Lh t)) →
      IsExactRIODRun X ℓ h η x a → (∀ t, u t ∈ X) →
      ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t (u t)) +
          μ / 2 * ∑ t ∈ range N, dist (x (t + 1)) (u t) ^ 2 ≤
        (dist (x 0) (u 0) ^ 2 + 2 * D * ∑ t ∈ range (N - 1), dist (u t) (u (t + 1))) /
            (2 * η) + η / 2 * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2

/-! ### Inexact updates -/

/-- **One step of RIOD with inexact updates.** Let the loss `ℓ` be strongly convex with modulus
`μ ≥ 0`, `μ η ≤ 1`, and let the hint `h` be convex with an `L`-Lipschitz gradient `gh`. For a
step from `x` with the exact proximal points `q`, `p`, the played point `a` and the new point
`b`, with precision `ε`, `2 η ε < 1/4`, and for all `0 < Δ ≤ 1`, `E > 0` and `u ∈ X`,
`ℓ(a) - ℓ(u) ≤ ⟪g(a) - gh(a), -logMap a b⟫ + (d(x, u)² + (Δ - 1 - μη/2) d(b, u)²) / (2η)
  + ((C - 3/4) d(q, b)² + (C - 1) d(q, x)²) / (2η) + E Δ / 2`
with the constant `C = riodConstant η L κmin (2 η ε) Δ E ‖gh a‖`. If `C + 2 η ε ≤ 1/4`, then
`ℓ(a) - ℓ(u) ≤ η ‖g(a) - gh(a)‖² + (d(x, u)² + (Δ - 1 - μη/2) d(b, u)²) / (2η) + E Δ / 2`. -/
def RIODStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (ℓ h : M → ℝ) (g gh : ∀ x, T x) (μ L η ε Δ E : ℝ) (x q p a b u : M),
      GConvexSet X → 0 < η → 0 ≤ μ → μ * η ≤ 1 → StronglyGConvexOn X ℓ g μ →
      GConvexOn X h gh → GLipschitzGradOn X gh L → IsRIODStep X ℓ h η ε x q p a b → 0 ≤ ε →
      2 * η * ε < 1 / 4 → 0 < Δ → Δ ≤ 1 → 0 < E → u ∈ X →
      ℓ a - ℓ u ≤ ⟪g a - gh a, -logMap a b⟫ +
          1 / (2 * η) * (dist x u ^ 2 + (Δ - 1 - μ * η / 2) * dist b u ^ 2) +
          1 / (2 * η) *
            ((riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 3 / 4) * dist q b ^ 2 +
              (riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 1) * dist q x ^ 2) +
          E * Δ / 2 ∧
        (riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ + 2 * η * ε ≤ 1 / 4 →
          ℓ a - ℓ u ≤ η * ‖g a - gh a‖ ^ 2 +
            1 / (2 * η) * (dist x u ^ 2 + (Δ - 1 - μ * η / 2) * dist b u ^ 2) + E * Δ / 2)

/-- **The precision of RIOD covers the errors.** For `η > 0`, `κ ≤ 0`, `D > 0` and
`0 ≤ γ ≤ G`, the precision `ε_t = riodPrecision η L κ D G t` satisfies `0 ≤ ε_t`,
`2 η ε_t < 1/4`, and with `Δ = (t + 2)⁻²` and `E = D² / η` the constant of the error terms for a
gradient of norm `γ` satisfies `C + 2 η ε_t ≤ 1/4`. -/
def RIODPrecision : Prop :=
  ∀ (η L κ D G γ : ℝ) (t : ℕ), 0 < η → κ ≤ 0 → 0 < D → 0 ≤ γ → γ ≤ G →
    0 ≤ riodPrecision η L κ D G t ∧ 2 * η * riodPrecision η L κ D G t < 1 / 4 ∧
      riodConstant η L κ (2 * η * riodPrecision η L κ D G t) ((((t : ℝ) + 2) ^ 2)⁻¹)
        (D ^ 2 / η) γ + 2 * η * riodPrecision η L κ D G t ≤ 1 / 4

/-- **Theorem 7, the dynamic regret of RIOD.** Let the set `X` have diameter at most `D`, let
the losses be strongly convex with modulus `μ ≥ 0`, `μ η ≤ 1`, and let the hints be convex with
`L`-Lipschitz gradients of norm at most `G` at the played points. For a run of RIOD with the
precisions `riodPrecision η L κmin D G t` and comparators `u_t ∈ X`,
`∑_{t < N} (ℓ_t(a_t) - ℓ_t(u_t)) + (μ/4) ∑_{t < N} d(x_{t+1}, u_t)²
  ≤ (2 D ∑_{t < N - 1} d(u_t, u_{t+1}) + 3 D²) / (2 η) + η ∑_{t < N} ‖g_t(a_t) - gh_t(a_t)‖²`. -/
def RIODDynamicRegret : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (D : ℝ) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (μ L G η : ℝ)
      (x q p a u : ℕ → M), GConvexSet X → 0 < D → (∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D) → 0 < η →
      0 ≤ μ → μ * η ≤ 1 → (∀ t, StronglyGConvexOn X (ℓ t) (g t) μ) →
      (∀ t, GConvexOn X (h t) (gh t)) → (∀ t, GLipschitzGradOn X (gh t) L) →
      IsRIODRun X ℓ h η (riodPrecision η L κmin D G) x q p a → (∀ t, ‖gh t (a t)‖ ≤ G) →
      (∀ t, u t ∈ X) →
      ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t (u t)) +
          μ / 4 * ∑ t ∈ range N, dist (x (t + 1)) (u t) ^ 2 ≤
        (2 * D * ∑ t ∈ range (N - 1), dist (u t) (u (t + 1)) + 3 * D ^ 2) / (2 * η) +
          η * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2

/-- **Theorem 1, the regret of RIOD.** In the setting of Theorem 7 with convex losses, for
every `u ∈ X`,
`∑_{t < N} (ℓ_t(a_t) - ℓ_t(u)) ≤ 3 D² / (2 η) + η ∑_{t < N} ‖g_t(a_t) - gh_t(a_t)‖²`. -/
def RIODRegret : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (D : ℝ) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (L G η : ℝ)
      (x q p a : ℕ → M) (u : M), GConvexSet X → 0 < D → (∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D) →
      0 < η → (∀ t, GConvexOn X (ℓ t) (g t)) → (∀ t, GConvexOn X (h t) (gh t)) →
      (∀ t, GLipschitzGradOn X (gh t) L) →
      IsRIODRun X ℓ h η (riodPrecision η L κmin D G) x q p a → (∀ t, ‖gh t (a t)‖ ≤ G) →
      u ∈ X →
      ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t u) ≤
        3 * D ^ 2 / (2 * η) + η * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2

/-! ### Min-max problems: one step -/

/-- **Lemma 8, the online-to-min-max reduction.** Let `f` be strongly convex-concave with
modulus `μ ≥ 0`, `μ η ≤ 1`, with `L`-Lipschitz partial gradients. For a step of RIODA with
precision `ε`, `ε' = 2 η ε < 1/4`, for all `0 < Δ ≤ 1`, `Ex, Ey > 0` and `(u, v) ∈ X × Y`,
`f(a, v) - f(u, b) ≤ (d(x, u)² + d(y, v)² + (Δ - 1 - μη/2) (d(x', u)² + d(y', v)²)) / (2η)
  + (L + (Cx - 3/4)/(2η)) d(qx, x')² + (L + (Cy - 3/4)/(2η)) d(qy, y')²
  + (L (1 + 2ε') + (Cx - 1)/(2η)) d(qx, x)² + (L (1 + 2ε') + (Cy - 1)/(2η)) d(qy, y)²
  + (Ex + Ey) Δ / 2`,
where `Cx` and `Cy` are the constants of the error terms of the two players. -/
def OnlineToMinMax : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η ε Δ Ex Ey : ℝ) (x : M) (y : N) (qx px : M) (qy py : N) (a : M) (b : N) (x' : M)
      (y' : N) (u : M) (v : N), GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → μ * η ≤ 1 →
      0 ≤ L → StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L → x ∈ X →
      y ∈ Y → IsRIODAStep X Y f η ε x y qx px qy py a b x' y' → 0 ≤ ε → 2 * η * ε < 1 / 4 →
      0 < Δ → Δ ≤ 1 → 0 < Ex → 0 < Ey → u ∈ X → v ∈ Y →
      f a v - f u b ≤
        1 / (2 * η) * (dist x u ^ 2 + dist y v ^ 2 +
          (Δ - 1 - μ * η / 2) * (dist x' u ^ 2 + dist y' v ^ 2)) +
        (L + 1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ - 3 / 4)) *
          dist qx x' ^ 2 +
        (L + 1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ - 3 / 4)) *
          dist qy y' ^ 2 +
        (L * (1 + 2 * (2 * η * ε)) +
          1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ - 1)) *
          dist qx x ^ 2 +
        (L * (1 + 2 * (2 * η * ε)) +
          1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ - 1)) *
          dist qy y ^ 2 +
        (Ex + Ey) * Δ / 2

/-- **One step of RIODA.** In the setting of Lemma 8, if `4 η L ≤ 1` and the two constants of
the error terms are at most `1/4`, then
`f(a, v) - f(u, b) ≤ (d(x, u)² + d(y, v)² + (Δ - 1 - μη/2) (d(x', u)² + d(y', v)²)) / (2η)
  + (Ex + Ey) Δ / 2`. -/
def RIODAStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η ε Δ Ex Ey : ℝ) (x : M) (y : N) (qx px : M) (qy py : N) (a : M) (b : N) (x' : M)
      (y' : N) (u : M) (v : N), GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → μ * η ≤ 1 →
      0 ≤ L → 4 * η * L ≤ 1 → StronglyConvexConcaveOn X Y f gx gy μ →
      SaddleLipschitzOn X Y gx gy L → x ∈ X → y ∈ Y →
      IsRIODAStep X Y f η ε x y qx px qy py a b x' y' → 0 ≤ ε → 2 * η * ε < 1 / 4 → 0 < Δ →
      Δ ≤ 1 → 0 < Ex → 0 < Ey → u ∈ X → v ∈ Y →
      riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ ≤ 1 / 4 →
      riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ ≤ 1 / 4 →
      f a v - f u b ≤
        1 / (2 * η) * (dist x u ^ 2 + dist y v ^ 2 +
          (Δ - 1 - μ * η / 2) * (dist x' u ^ 2 + dist y' v ^ 2)) + (Ex + Ey) * Δ / 2

/-- **The precision of RIODA covers the errors.** For `L > 0`, `κ ≤ 0`, `E > 0`, `0 < Δ ≤ 1`
and `0 ≤ γ ≤ G`, the precision `ε = riodaPrecision L κ G E Δ` and `η = 1 / (4 L)` satisfy
`0 ≤ ε`, `2 η ε < 1/4`, and the constant of the error terms for a gradient of norm `γ` is at
most `1/4`. -/
def RIODAPrecision : Prop :=
  ∀ (L κ G E Δ γ : ℝ), 0 < L → κ ≤ 0 → 0 < E → 0 < Δ → Δ ≤ 1 → 0 ≤ γ → γ ≤ G →
    0 ≤ riodaPrecision L κ G E Δ ∧ 2 * (1 / (4 * L)) * riodaPrecision L κ G E Δ < 1 / 4 ∧
      riodConstant (1 / (4 * L)) L κ (2 * (1 / (4 * L)) * riodaPrecision L κ G E Δ) Δ E γ ≤
        1 / 4

/-! ### Min-max problems: rates -/

/-- **Theorem 3 for convex-concave functions.** Let `f` be convex-concave on `X × Y` with
`L`-Lipschitz partial gradients, with a saddle point `(xs, ys)`, and let
`A₀ = d(x_0, xs)² + d(y_0, ys)²`. Consider a run of RIODA with `η = 1 / (4 L)` and the
precisions of the algorithm for the target accuracy `ε₀`, where the partial gradients of the
hints at the played points have norm at most `G`. Then
`d(x_t, xs)² + d(y_t, ys)² ≤ 2 A₀ + ε₀ / (12 L)` for all `t`, the uniform geodesic averages
`(ā_t, b̄_t)` of the played points satisfy
`(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀ + ε₀ / 4`, and
`f(ā_t, ys) - f(xs, b̄_t) ≤ ε₀` as soon as `t + 1 ≥ 8 L A₀ / ε₀`. -/
def RIODAConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L G ε₀ : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y → 0 < L → 0 < ε₀ →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecision L κmin G (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹)) x y qx px qy py a
        b →
      (∀ t, ‖gx (a t) (y t)‖ ≤ G) → (∀ t, ‖gy (x t) (b t)‖ ≤ G) →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / (12 * L)) ∧
        (∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
            f xs (geodesicAverage (fun _ => 1) b t)) ≤
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / 4) ∧
        ∀ t : ℕ, 8 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) ≤ ε₀ * ((t : ℝ) + 1) →
          f (geodesicAverage (fun _ => 1) a t) ys - f xs (geodesicAverage (fun _ => 1) b t) ≤
            ε₀

/-- **An approximate saddle point on bounded sets.** In the setting of Theorem 3 for
convex-concave functions, without a saddle point, let `X` and `Y` have diameters at most `DX`
and `DY`. Then the uniform geodesic averages `(ā_t, b̄_t)` of the played points form an
`ε`-saddle point with `ε = (4 L (DX² + DY²) + ε₀ / 6) / (t + 1)`: for all `(u, v) ∈ X × Y`,
`f(ā_t, v) - f(u, b̄_t) ≤ ε`. -/
def RIODADualityGap : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (DX DY : ℝ) (f : M → N → ℝ) (gx : ∀ x : M, N → T x)
      (gy : M → ∀ y : N, S y) (L G ε₀ : ℝ) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M)
      (qy py : ℕ → N) (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y →
      (∀ u ∈ X, ∀ u' ∈ X, dist u u' ≤ DX) → (∀ v ∈ Y, ∀ v' ∈ Y, dist v v' ≤ DY) → 0 < L →
      0 < ε₀ → StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecision L κmin G (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹)) x y qx px qy py a
        b →
      (∀ t, ‖gx (a t) (y t)‖ ≤ G) → (∀ t, ‖gy (x t) (b t)‖ ≤ G) →
      ∀ t : ℕ, IsApproxSaddlePointOn X Y f
        ((4 * L * (DX ^ 2 + DY ^ 2) + ε₀ / 6) / ((t : ℝ) + 1))
        (geodesicAverage (fun _ => 1) a t) (geodesicAverage (fun _ => 1) b t)

/-- **Theorem 3 for strongly convex-concave functions.** Let `f` be strongly convex-concave on
`X × Y` with modulus `0 < μ ≤ L`, with `L`-Lipschitz partial gradients and a saddle point
`(xs, ys)`, and let `A₀ = d(x_0, xs)² + d(y_0, ys)²`. Consider a run of RIODA with
`η = 1 / (4 L)` and the precisions of the algorithm for the target accuracy `ε₀`. Then
`d(x_t, xs)² + d(y_t, ys)² ≤ (1 + μ / (16 L))⁻ᵗ A₀ + ε₀ / (8 L)`, the played points satisfy
`f(a_t, ys) - f(xs, b_t) ≤ 2 L (1 + μ / (16 L))⁻ᵗ A₀ + 5 ε₀ / 16`, and
`f(a_t, ys) - f(xs, b_t) ≤ ε₀` as soon as `t + 1 ≥ (17 L / μ) log (4 L A₀ / ε₀)`. -/
def RIODAStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L G ε₀ : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M)
      (qy py : ℕ → N) (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y → 0 < μ → μ ≤ L →
      0 < ε₀ → StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecision L κmin G (ε₀ / 4)
          (min ((((t : ℝ) + 2) ^ 2)⁻¹) (μ / (16 * L)))) x y qx px qy py a b →
      (∀ t, ‖gx (a t) (y t)‖ ≤ G) → (∀ t, ‖gy (x t) (b t)‖ ≤ G) →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          ((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) +
            ε₀ / (8 * L)) ∧
        (∀ t, f (a t) ys - f xs (b t) ≤
          2 * L * (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) +
            5 * ε₀ / 16) ∧
        ∀ t : ℕ, 17 * L * Real.log (4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) / ε₀) ≤
          ((t : ℝ) + 1) * μ → f (a t) ys - f xs (b t) ≤ ε₀

/-! ### Min-max problems: exact updates -/

/-- **One step of RIODA with exact updates.** Let `f` be strongly convex-concave with modulus
`μ ≥ 0`, with `L`-Lipschitz partial gradients, and let `η L ≤ 1`. If `a`, `b` are proximal
points of `x`, `y` for the hints `f(·, y)`, `-f(x, ·)`, and `x'`, `y'` are proximal points of
`x`, `y` for the losses `f(·, b)`, `-f(a, ·)`, then for all `(u, v) ∈ X × Y`,
`f(a, v) - f(u, b) ≤ (d(x, u)² + d(y, v)² - (1 + μη) (d(x', u)² + d(y', v)²)) / (2η)`. -/
def RIODAExactStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η : ℝ) (x : M) (y : N) (a : M) (b : N) (x' : M) (y' : N) (u : M) (v : N),
      GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → 0 ≤ L → η * L ≤ 1 →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L → x ∈ X → y ∈ Y →
      IsProximalPoint X (fun z => f z y) η x a → IsProximalPoint Y (fun w => -f x w) η y b →
      IsProximalPoint X (fun z => f z b) η x x' → IsProximalPoint Y (fun w => -f a w) η y y' →
      u ∈ X → v ∈ Y →
      f a v - f u b ≤ 1 / (2 * η) * (dist x u ^ 2 + dist y v ^ 2 -
        (1 + μ * η) * (dist x' u ^ 2 + dist y' v ^ 2))

/-- **RIODA with exact updates on a convex-concave problem.** For a run with exact updates,
`η L ≤ 1`, and every `(u, v) ∈ X × Y`, the uniform geodesic averages `(ā_t, b̄_t)` of the
played points satisfy
`(t + 1) (f(ā_t, v) - f(u, b̄_t)) ≤ (d(x_0, u)² + d(y_0, v)²) / (2η)`. -/
def RIODAExactConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L η : ℝ) (x : ℕ → M) (y : ℕ → N) (a : ℕ → M) (b : ℕ → N) (u : M) (v : N),
      GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ L → η * L ≤ 1 →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsExactRIODARun X Y f η x y a b → u ∈ X → v ∈ Y →
      ∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) v -
          f u (geodesicAverage (fun _ => 1) b t)) ≤
        1 / (2 * η) * (dist (x 0) u ^ 2 + dist (y 0) v ^ 2)

/-- **RIODA with exact updates against a saddle point.** For a run with exact updates,
`η L ≤ 1`, a strongly convex-concave function with modulus `μ ≥ 0` and a saddle point
`(xs, ys)`, with `A₀ = d(x_0, xs)² + d(y_0, ys)²`,
`d(x_t, xs)² + d(y_t, ys)² ≤ (1 + μη)⁻ᵗ A₀` and
`f(a_t, ys) - f(xs, b_t) ≤ (1 + μη)⁻ᵗ A₀ / (2η)`. -/
def RIODAExactSaddle : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (a : ℕ → M) (b : ℕ → N),
      GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → 0 ≤ L → η * L ≤ 1 →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → IsExactRIODARun X Y f η x y a b →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          ((1 + μ * η)⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
        ∀ t, f (a t) ys - f xs (b t) ≤
          1 / (2 * η) * (((1 + μ * η)⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2))

/-! ### Min-max problems without constraints -/

/-- **A proximal point and a minimizer of a nearby function.** Let `q` be a proximal point of
`x` over `X` for a smooth function `h` with the gradient `gh`, and let `xs` minimize over `X` a
convex function `hs` with the gradient `gs`. If `‖gh q - gs q‖ ≤ δ`, then
`d(q, x)² + d(q, xs)² ≤ d(x, xs)² + 2 η δ d(q, xs)`, and therefore
`d(q, xs) ≤ d(x, xs) + 2 η δ` and `d(q, x)² ≤ d(x, xs)² + (η δ)²`. -/
def ProxNearMinimizer : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (h hs : M → ℝ) (gh gs : ∀ x, T x) (Lh η δ : ℝ) (x q xs : M), GConvexSet X →
      0 < η → GSmoothOn X h gh Lh → GConvexOn X hs gs → xs ∈ X → (∀ z ∈ X, hs xs ≤ hs z) →
      IsProximalPoint X h η x q → ‖gh q - gs q‖ ≤ δ →
      dist q x ^ 2 + dist q xs ^ 2 ≤ dist x xs ^ 2 + 2 * η * δ * dist q xs ∧
        dist q xs ≤ dist x xs + 2 * (η * δ) ∧ dist q x ^ 2 ≤ dist x xs ^ 2 + (η * δ) ^ 2

/-- **The gradient at an interior proximal point.** In a space with an exponential map, let `q`
be a proximal point of `x` over `X` for a smooth function `h` with the gradient `gh`. If a
closed ball of positive radius around `q` lies in `X`, then `gh q = η⁻¹ • logMap q x`. -/
def ProxGradientInterior : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (κ : ℝ),
    CosineUpper M κ →
    ∀ (X : Set M) (h : M → ℝ) (gh : ∀ x, T x) (Lh η r : ℝ) (x q : M), GConvexSet X →
      GSmoothOn X h gh Lh → 0 < η → IsProximalPoint X h η x q → 0 < r →
      Metric.closedBall q r ⊆ X → gh q = η⁻¹ • logMap q x

/-- **Proposition 9, the points of a step and a saddle point.** Let `f` be strongly
convex-concave with modulus `μ ≥ 0`, with `L`-Lipschitz partial gradients and a saddle point
`(xs, ys)`, and let `4 η L ≤ 1`. For a step of RIODA from `(x, y)` with relative precision
`2 η ε ≤ 1/16`, with `dx = d(x, xs)` and `dy = d(y, ys)`:
`d(qx, xs) ≤ dx + dy/2`, `d(qx, x)² ≤ dx² + dy²/16`, `d(a, qx) ≤ d(qx, x)/4`,
`d(a, xs) ≤ (3/2) dx + (5/8) dy`, `d(px, xs) ≤ (21/16) dx + (3/4) dy` and
`d(x', xs) ≤ (121/64) dx + (15/16) dy`, and the same for the other player. -/
def RIODADistances : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η ε : ℝ) (xs : M) (ys : N) (x : M) (y : N) (qx px : M) (qy py : N) (a : M) (b : N)
      (x' : M) (y' : N), GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → 0 ≤ L →
      4 * η * L ≤ 1 → StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → x ∈ X → y ∈ Y →
      IsRIODAStep X Y f η ε x y qx px qy py a b x' y' → 2 * η * ε ≤ 1 / 16 →
      (dist qx xs ≤ dist x xs + dist y ys / 2 ∧ dist qy ys ≤ dist y ys + dist x xs / 2) ∧
        (dist qx x ^ 2 ≤ dist x xs ^ 2 + dist y ys ^ 2 / 16 ∧
          dist qy y ^ 2 ≤ dist y ys ^ 2 + dist x xs ^ 2 / 16) ∧
        (dist a qx ≤ dist qx x / 4 ∧ dist b qy ≤ dist qy y / 4) ∧
        (dist a xs ≤ 3 / 2 * dist x xs + 5 / 8 * dist y ys ∧
          dist b ys ≤ 3 / 2 * dist y ys + 5 / 8 * dist x xs) ∧
        (dist px xs ≤ 21 / 16 * dist x xs + 3 / 4 * dist y ys ∧
          dist py ys ≤ 21 / 16 * dist y ys + 3 / 4 * dist x xs) ∧
        (dist x' xs ≤ 121 / 64 * dist x xs + 15 / 16 * dist y ys ∧
          dist y' ys ≤ 121 / 64 * dist y ys + 15 / 16 * dist x xs)

/-- **The precision of RIODA for unconstrained problems covers the errors.** For `L > 0`,
`κ ≤ 0`, `c ≥ 1` and `η = 1 / (4 L)`, the precision `ε = riodaPrecisionUnconstrained L κ R c`
satisfies `0 ≤ ε` and `2 η ε ≤ 1/16`. If `Δ⁻¹ ≤ 2 c`, `d² ≤ 2 R²` and `0 ≤ G ≤ (17/4) L d`,
then for every `e > 0` the constant of the error terms for `Δ`, `E = (L/2) d² + e` and a
gradient of norm `G` is at most `1/4`. -/
def RIODAUnconstrainedPrecision : Prop :=
  ∀ (L κ R c Δ e d G : ℝ), 0 < L → κ ≤ 0 → 1 ≤ c → Δ⁻¹ ≤ 2 * c → 0 < e → d ^ 2 ≤ 2 * R ^ 2 →
    0 ≤ G → G ≤ 17 / 4 * L * d →
    0 ≤ riodaPrecisionUnconstrained L κ R c ∧
      2 * (1 / (4 * L)) * riodaPrecisionUnconstrained L κ R c ≤ 1 / 16 ∧
      riodConstant (1 / (4 * L)) L κ (2 * (1 / (4 * L)) * riodaPrecisionUnconstrained L κ R c) Δ
        (L / 2 * d ^ 2 + e) G ≤ 1 / 4

/-- **One step of RIODA on an unconstrained problem.** Let both spaces have exponential maps.
Let `f` be strongly convex-concave on `X × Y` with modulus `0 ≤ μ ≤ 4 L`, with `L`-Lipschitz
partial gradients and a saddle point `(xs, ys)`, and let `X` and `Y` contain the closed balls
of radius `3 R` around `xs` and `ys`. Consider a step of RIODA from `(x, y)` with
`d(x, xs)² + d(y, ys)² ≤ 2 R²`, with `η = 1 / (4 L)` and the precision of the algorithm for a
number `c ≥ 1`, and let `(2 c)⁻¹ ≤ Δ ≤ 1`. Then `d(a, xs) ≤ 3 R` and `d(b, ys) ≤ 3 R`, and for
all `(u, v) ∈ X × Y`,
`f(a, v) - f(u, b) ≤ 2 L (d(x, u)² + d(y, v)² + (Δ - 1 - μ / (8 L)) (d(x', u)² + d(y', v)²))`. -/
def RIODAUnconstrainedStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] {N : Type u'}
    [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] [HasExpMap N S] (κmin κmax : ℝ),
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → CosineUpper N κmin →
    CosineLower N κmax → HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L R c Δ : ℝ) (xs : M) (ys : N) (x : M) (y : N) (qx px : M) (qy py : N) (a : M) (b : N)
      (x' : M) (y' : N), GConvexSet X → GConvexSet Y → 0 < L → 0 < R → 0 ≤ μ → μ ≤ 4 * L →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → Metric.closedBall xs (3 * R) ⊆ X →
      Metric.closedBall ys (3 * R) ⊆ Y → x ∈ X → y ∈ Y →
      IsRIODAStep X Y f (1 / (4 * L)) (riodaPrecisionUnconstrained L κmin R c) x y qx px qy py
        a b x' y' →
      1 ≤ c → 0 < Δ → Δ ≤ 1 → Δ⁻¹ ≤ 2 * c → dist x xs ^ 2 + dist y ys ^ 2 ≤ 2 * R ^ 2 →
      dist a xs ≤ 3 * R ∧ dist b ys ≤ 3 * R ∧ ∀ u ∈ X, ∀ v ∈ Y, f a v - f u b ≤
        2 * L * (dist x u ^ 2 + dist y v ^ 2 +
          (Δ - 1 - μ / (8 * L)) * (dist x' u ^ 2 + dist y' v ^ 2))

/-- **Theorem 5 for convex-concave functions.** Let both spaces have exponential maps. Let `f`
be convex-concave on `X × Y` with `L`-Lipschitz partial gradients and a saddle point
`(xs, ys)`, let `A₀ = d(x_0, xs)² + d(y_0, ys)² ≤ R²`, and let `X` and `Y` contain the closed
balls of radius `3 R` around `xs` and `ys`. For a run of RIODA with `η = 1 / (4 L)` and the
precisions `riodaPrecisionUnconstrained L κmin R (2 (t + 2)²)`:
`d(x_t, xs)² + d(y_t, ys)² ≤ 2 A₀`, the played points satisfy `d(a_t, xs) ≤ 3 R` and
`d(b_t, ys) ≤ 3 R`, their uniform geodesic averages satisfy
`(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀`, and `f(ā_t, ys) - f(xs, b̄_t) ≤ ε₀` as soon as
`t + 1 ≥ 4 L A₀ / ε₀`. -/
def RIODAUnconstrainedConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] {N : Type u'}
    [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] [HasExpMap N S] (κmin κmax : ℝ),
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → CosineUpper N κmin →
    CosineLower N κmax → HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L R : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y → 0 < L → 0 < R →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → Metric.closedBall xs (3 * R) ⊆ X →
      Metric.closedBall ys (3 * R) ⊆ Y →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecisionUnconstrained L κmin R (2 * ((t : ℝ) + 2) ^ 2)) x y qx px qy py
        a b →
      dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2 →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
        (∀ t, dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R) ∧
        (∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
            f xs (geodesicAverage (fun _ => 1) b t)) ≤
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
        ∀ (ε₀ : ℝ) (t : ℕ),
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) ≤ ε₀ * ((t : ℝ) + 1) →
          f (geodesicAverage (fun _ => 1) a t) ys - f xs (geodesicAverage (fun _ => 1) b t) ≤
            ε₀

/-- **Theorem 5 for strongly convex-concave functions.** In the setting of Theorem 5, let `f`
be strongly convex-concave with modulus `0 < μ ≤ L`. For a run of RIODA with `η = 1 / (4 L)`
and the precision `riodaPrecisionUnconstrained L κmin R (8 L / μ)` in every round:
`d(x_t, xs)² + d(y_t, ys)² ≤ (1 + μ / (16 L))⁻ᵗ A₀`, the played points satisfy
`d(a_t, xs) ≤ 3 R`, `d(b_t, ys) ≤ 3 R` and
`f(a_t, ys) - f(xs, b_t) ≤ 2 L (1 + μ / (16 L))⁻ᵗ A₀`. In particular
`f(a_t, ys) - f(xs, b_t) ≤ ε₀` as soon as `t ≥ (17 L / μ) log (2 L A₀ / ε₀)`, and, if
`log (2 L R² / ε₀) ≥ 2 μ / L`, as soon as `t + 1 ≥ (17 L / μ) log (2 L R² / ε₀)`. -/
def RIODAUnconstrainedStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] {N : Type u'}
    [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] [HasExpMap N S] (κmin κmax : ℝ),
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → CosineUpper N κmin →
    CosineLower N κmax → HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L R : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y → 0 < μ → μ ≤ L → 0 < R →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → Metric.closedBall xs (3 * R) ⊆ X →
      Metric.closedBall ys (3 * R) ⊆ Y →
      IsRIODARun X Y f (1 / (4 * L))
        (fun _ => riodaPrecisionUnconstrained L κmin R (8 * L / μ)) x y qx px qy py a b →
      dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2 →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          ((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
        (∀ t, dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R) ∧
        (∀ t, f (a t) ys - f xs (b t) ≤
          2 * L * (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2))) ∧
        (∀ (ε₀ : ℝ) (t : ℕ), 0 < ε₀ →
          17 * L * Real.log (2 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) / ε₀) ≤
            (t : ℝ) * μ → f (a t) ys - f xs (b t) ≤ ε₀) ∧
        ∀ (ε₀ : ℝ) (t : ℕ), 0 < ε₀ → 2 * μ / L ≤ Real.log (2 * L * R ^ 2 / ε₀) →
          17 * L * Real.log (2 * L * R ^ 2 / ε₀) ≤ ((t : ℝ) + 1) * μ →
          f (a t) ys - f xs (b t) ≤ ε₀

/-! ### Implementing the updates -/

/-- **Corollary 23, the warm start of the composite method.** Let `f` be convex and `L`-smooth
on `X` with the gradient `gf`. After a step of the composite method for `F = f + g` from
`x ∈ X`, for every `z ∈ X`: `F(x') - F(z) ≤ (L/2) d(x, z)²`. -/
def CompositeWarmStart : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f g : M → ℝ)
    (gf : ∀ x, T x) (L : ℝ) (x x' z : M), GConvexOn X f gf → GSmoothOn X f gf L → x ∈ X →
    IsCompositeStep X gf g L x x' → z ∈ X → f x' + g x' - (f z + g z) ≤ L / 2 * dist x z ^ 2

/-- **Corollary 24.** In the same situation let `X` be geodesically convex, let `F = f + g` be
strongly geodesically convex on `X` with modulus `μ`, and let `xs` minimize `F` over `X`. Then
`μ d(x', xs)² ≤ L d(x, xs)²`. In particular a step does not increase the distance to the
minimizer if `L ≤ μ`. -/
def CompositeNonexpansive : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (f g : M → ℝ)
    (gf : ∀ x, T x) (L μ : ℝ) (xs x x' : M), GConvexSet X → GConvexOn X f gf →
    GSmoothOn X f gf L → StronglyGeodesicallyConvexOn X (fun y => f y + g y) μ → xs ∈ X →
    (∀ y ∈ X, f xs + g xs ≤ f y + g y) → x ∈ X → IsCompositeStep X gf g L x x' →
    μ * dist x' xs ^ 2 ≤ L * dist x xs ^ 2

/-- **The composite method for a proximal problem.** Let the lower cosine inequality hold for
`κ ≤ 0`. Let `h` be convex and `L`-smooth on the geodesically convex set `X`, and let `q` be
the proximal point of `x ∈ X`. For a run `y` of the composite method for the proximal problem
and all `s`: `y s ∈ X`, `d(y s, q)² ≤ (L η)ˢ d(x, q)²`, and the value of the proximal problem
at `y (s + 1)` exceeds its minimum by at most
`(L/2) min {(1 - min {1/(4 L η), 1/2})ˢ, (L η)ˢ} d(x, q)²`. -/
def CompositeProxRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ (X : Set M) (h : M → ℝ) (gh : ∀ x, T x) (L η : ℝ) (x q : M) (y : ℕ → M), GConvexSet X →
      0 < η → 0 < L → GConvexOn X h gh → GSmoothOn X h gh L → x ∈ X →
      IsProximalPoint X h η x q → IsCompositeProxRun X gh L η x y →
      ∀ s : ℕ, y s ∈ X ∧ dist (y s) q ^ 2 ≤ (L * η) ^ s * dist x q ^ 2 ∧
        h (y (s + 1)) + dist (y (s + 1)) x ^ 2 / (2 * η) - (h q + dist q x ^ 2 / (2 * η)) ≤
          L / 2 * min ((1 - min (1 / (4 * L * η)) (1 / 2)) ^ s) ((L * η) ^ s) * dist x q ^ 2

/-- **A criterion with the gradient.** Let `κmax ≤ 0`, let `h` be convex on the geodesically
convex set `X` with the gradient `gh`, and let `q` be the proximal point of `x`. If `a ∈ X` and
`‖gh a - η⁻¹ • logMap a x‖² ≤ ε d(x, a)² / (η + 2 η² ε)`, then `a` satisfies the criterion of
an update with the precision `ε`:
`h(a) + d(a, x)² / (2η) ≤ h(q) + d(q, x)² / (2η) + ε d(x, q)²`. -/
def ProxGradientCriterion : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (h : M → ℝ) (gh : ∀ x, T x) (η ε : ℝ) (x q a : M), GConvexSet X → 0 < η →
      0 ≤ ε → GConvexOn X h gh → IsProximalPoint X h η x q → a ∈ X →
      ‖gh a - η⁻¹ • logMap a x‖ ^ 2 ≤ ε * dist x a ^ 2 / (η + 2 * η ^ 2 * ε) →
      h a + dist a x ^ 2 / (2 * η) ≤ h q + dist q x ^ 2 / (2 * η) + ε * dist x q ^ 2

/-- **Corollary 2, with the composite method.** Let the loss `ℓ` and the hint `h` be convex and
`L`-smooth on `X`, and let `q` and `p` be the proximal points of `x ∈ X` for the hint and for
the loss. Let `y` and `y'` be runs of the composite method for the two proximal problems. For
`ε > 0`, the points `y (τ + 1)` and `y' (τ' + 1)` are a step of RIOD with the precision `ε` as
soon as `min {1/(4 L η), 1/2} · τ ≥ log (L / (2 ε))` and the same for `τ'`. -/
def RIODImplement : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineLower M κ → κ ≤ 0 →
    ∀ (X : Set M) (ℓ h : M → ℝ) (g gh : ∀ x, T x) (L η ε : ℝ) (x q p : M) (y y' : ℕ → M)
      (τ τ' : ℕ), GConvexSet X → 0 < L → 0 < η → GConvexOn X ℓ g → GSmoothOn X ℓ g L →
      GConvexOn X h gh → GSmoothOn X h gh L → x ∈ X → IsProximalPoint X h η x q →
      IsProximalPoint X ℓ η x p → IsCompositeProxRun X gh L η x y →
      IsCompositeProxRun X g L η x y' → 0 < ε →
      Real.log (L / (2 * ε)) ≤ min (1 / (4 * L * η)) (1 / 2) * τ →
      Real.log (L / (2 * ε)) ≤ min (1 / (4 * L * η)) (1 / 2) * τ' →
      IsRIODStep X ℓ h η ε x q p (y (τ + 1)) (y' (τ' + 1))

/-- **Corollaries 4 and 6, with the composite method.** Let `f` be strongly convex-concave on
`X × Y` with modulus `μ ≥ 0`, with `L`-Lipschitz partial gradients. For a round of RIODA with
the composite method from `(x, y) ∈ X × Y`, with `τ + 1` steps for each of the four proximal
problems, the played points `ya (τ + 1)`, `yb (τ + 1)` and the points `yx (τ + 1)`,
`yy (τ + 1)` are a step of RIODA with `η = 1 / (4 L)` and the precision `ε`, as soon as
`(L/2) 4^{-τ} ≤ ε`. -/
def RIODAImplement : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κ : ℝ), CosineLower M κ → CosineLower N κ → κ ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L ε : ℝ) (x : M) (y : N) (qx px : M) (qy py : N) (ya yx : ℕ → M) (yb yy : ℕ → N)
      (τ : ℕ), GConvexSet X → GConvexSet Y → 0 < L → 0 ≤ μ →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L → x ∈ X → y ∈ Y →
      IsCompositeRIODARound X Y f gx gy L τ x y qx px qy py ya yx yb yy →
      L / 2 * (1 / 4) ^ τ ≤ ε →
      IsRIODAStep X Y f (1 / (4 * L)) ε x y qx px qy py (ya (τ + 1)) (yb (τ + 1))
        (yx (τ + 1)) (yy (τ + 1))

/-- **Corollaries 4 and 6, the numbers of steps.** For the precision of RIODA on constrained
problems, `(L/2) 4^{-τ} ≤ ε` holds as soon as `4^τ ≥ Δ⁻¹ (40 + (G²/L) (E⁻¹ + 12 |κ| / L)) / 2`.
For the precision on problems without constraints it holds as soon as
`4^τ ≥ 4 c (37 + 2385 R² |κ|)`. -/
def RIODAPrecisionSteps : Prop :=
  (∀ (L κ G E Δ : ℝ) (τ : ℕ), 0 < L → κ ≤ 0 → 0 < E → 0 < Δ → Δ ≤ 1 →
      riodaCompositeThreshold L κ G E Δ ≤ 4 ^ τ →
      L / 2 * (1 / 4) ^ τ ≤ riodaPrecision L κ G E Δ) ∧
    ∀ (L κ R c : ℝ) (τ : ℕ), 0 < L → κ ≤ 0 → 1 ≤ c →
      riodaUnconstrainedCompositeThreshold κ R c ≤ 4 ^ τ →
      L / 2 * (1 / 4) ^ τ ≤ riodaPrecisionUnconstrained L κ R c

/-- **Corollary 6, the points of the composite method stay near the saddle point.** In the
situation of `RIODAImplement`, let `(xs, ys)` be a saddle point and
`d(x, xs)² + d(y, ys)² ≤ 2 R²`. Then all points of the two runs for the hints are within `4 R`
of the saddle point, and all points of the two runs for the losses within `5 R`. -/
def RIODACompositeIterates : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L R : ℝ) (xs : M) (ys : N) (x : M) (y : N) (qx px : M) (qy py : N) (ya yx : ℕ → M)
      (yb yy : ℕ → N) (τ : ℕ), GConvexSet X → GConvexSet Y → 0 < L → 0 ≤ μ → 0 ≤ R →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → x ∈ X → y ∈ Y →
      IsCompositeRIODARound X Y f gx gy L τ x y qx px qy py ya yx yb yy →
      dist x xs ^ 2 + dist y ys ^ 2 ≤ 2 * R ^ 2 →
      ∀ s : ℕ, dist (ya s) xs ≤ 4 * R ∧ dist (yb s) ys ≤ 4 * R ∧ dist (yx s) xs ≤ 5 * R ∧
        dist (yy s) ys ≤ 5 * R

/-- **Corollary 2 with Theorem 1: RIOD with the composite method.** In the setting of Theorem 1
let the losses also be `L`-smooth. In round `t` let `y t` and `y' t` be runs of the composite
method for the proximal problems of `x t` for the hint and for the loss, let the point
`a_t = y t (τ t + 1)` be played and `x (t + 1) = y' t (τ t + 1)`, where
`min {1/(4 L η), 1/2} · τ_t ≥ log (4 L η m_t)` and
`m_t = max {4, (t + 2)² (15 + 8 η² L² + 2 η² ‖gh_t(a_t)‖² (D⁻² + 48 |κmin|))}`. Then the regret
against every `u ∈ X` is at most `3 D² / (2 η) + η ∑ ‖g_t(a_t) - gh_t(a_t)‖²`. The condition on
`τ_t` uses the gradient of the hint at the played point; no bound on the gradients occurs. -/
def RIODComposite : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (D : ℝ) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (L η : ℝ)
      (x q p : ℕ → M) (y y' : ℕ → ℕ → M) (τ : ℕ → ℕ) (u : M), GConvexSet X → 0 < D →
      (∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D) → 0 < L → 0 < η → (∀ t, GConvexOn X (ℓ t) (g t)) →
      (∀ t, GSmoothOn X (ℓ t) (g t) L) → (∀ t, GConvexOn X (h t) (gh t)) →
      (∀ t, GLipschitzGradOn X (gh t) L) → x 0 ∈ X →
      (∀ t, IsProximalPoint X (h t) η (x t) (q t)) →
      (∀ t, IsProximalPoint X (ℓ t) η (x t) (p t)) →
      (∀ t, IsCompositeProxRun X (gh t) L η (x t) (y t)) →
      (∀ t, IsCompositeProxRun X (g t) L η (x t) (y' t)) →
      (∀ t, x (t + 1) = y' t (τ t + 1)) →
      (∀ t, riodCompositeThreshold η L κmin D ‖gh t (y t (τ t + 1))‖ t ≤
        min (1 / (4 * L * η)) (1 / 2) * τ t) →
      u ∈ X →
      ∀ n : ℕ, ∑ t ∈ range n, (ℓ t (y t (τ t + 1)) - ℓ t u) ≤
        3 * D ^ 2 / (2 * η) + η * ∑ t ∈ range n,
          ‖g t (y t (τ t + 1)) - gh t (y t (τ t + 1))‖ ^ 2

/-- **Corollary 4 with Theorem 3: RIODA with the composite method.** In the setting of
Theorem 3 for convex-concave functions, let every round be a round of RIODA with the composite
method with `τ_t + 1` steps for each of the four proximal problems, and let the last points of
the runs for the losses be the next secondary points. Let
`4^{τ_t} ≥ (t + 2)² (40 + (G_t²/L) (6/ε₀ + 12 |κmin| / L)) / 2`, where `G_t` is the larger of
the norms of the two partial gradients of the hints at the played points. Then the uniform
geodesic averages of the played points satisfy
`(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀ + ε₀ / 4`. No bound on the gradients occurs. -/
def RIODAComposite : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L ε₀ : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (ya yx : ℕ → ℕ → M) (yb yy : ℕ → ℕ → N) (τ : ℕ → ℕ), GConvexSet X → GConvexSet Y →
      0 < L → 0 < ε₀ → StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → x 0 ∈ X → y 0 ∈ Y →
      (∀ t, IsCompositeRIODARound X Y f gx gy L (τ t) (x t) (y t) (qx t) (px t) (qy t) (py t)
        (ya t) (yx t) (yb t) (yy t)) →
      (∀ t, x (t + 1) = yx t (τ t + 1) ∧ y (t + 1) = yy t (τ t + 1)) →
      (∀ t : ℕ, riodaCompositeThreshold L κmin
        (max ‖gx (ya t (τ t + 1)) (y t)‖ ‖gy (x t) (yb t (τ t + 1))‖)
        (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹) ≤ 4 ^ τ t) →
      ∀ t : ℕ, ((t : ℝ) + 1) *
          (f (geodesicAverage (fun _ => 1) (fun t => ya t (τ t + 1)) t) ys -
            f xs (geodesicAverage (fun _ => 1) (fun t => yb t (τ t + 1)) t)) ≤
        4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / 4

/-- **Corollary 6 with Theorem 5: RIODA without constraints, with the composite method.** In
the setting of Theorem 5 for convex-concave functions, let every round be a round of RIODA with
the composite method with `τ_t + 1` steps for each of the four proximal problems, and let the
last points of the runs for the losses be the next secondary points. Let
`4^{τ_t} ≥ 8 (t + 2)² (37 + 2385 ρ_t² |κmin|)`, where `ρ_t` is the larger of the distances from
the two secondary points to the played points. Then all points of the runs for the hints are
within `4 R` of the saddle point and all points of the runs for the losses within `5 R`, and
the uniform geodesic averages of the played points satisfy
`(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀`. The number `R` does not occur in the method. -/
def RIODAUnconstrainedComposite : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] {N : Type u'}
    [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] [HasExpMap N S] (κmin κmax : ℝ),
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → CosineUpper N κmin →
    CosineLower N κmax → HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L R : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (ya yx : ℕ → ℕ → M) (yb yy : ℕ → ℕ → N) (τ : ℕ → ℕ), GConvexSet X → GConvexSet Y →
      0 < L → 0 < R → StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → Metric.closedBall xs (3 * R) ⊆ X →
      Metric.closedBall ys (3 * R) ⊆ Y → x 0 ∈ X → y 0 ∈ Y →
      (∀ t, IsCompositeRIODARound X Y f gx gy L (τ t) (x t) (y t) (qx t) (px t) (qy t) (py t)
        (ya t) (yx t) (yb t) (yy t)) →
      (∀ t, x (t + 1) = yx t (τ t + 1) ∧ y (t + 1) = yy t (τ t + 1)) →
      (∀ t : ℕ, riodaUnconstrainedCompositeThreshold κmin
        (max (dist (x t) (ya t (τ t + 1))) (dist (y t) (yb t (τ t + 1))))
        (2 * ((t : ℝ) + 2) ^ 2) ≤ 4 ^ τ t) →
      dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2 →
      (∀ t s, dist (ya t s) xs ≤ 4 * R ∧ dist (yb t s) ys ≤ 4 * R ∧
          dist (yx t s) xs ≤ 5 * R ∧ dist (yy t s) ys ≤ 5 * R) ∧
        ∀ t : ℕ, ((t : ℝ) + 1) *
            (f (geodesicAverage (fun _ => 1) (fun t => ya t (τ t + 1)) t) ys -
              f xs (geodesicAverage (fun _ => 1) (fun t => yb t (τ t + 1)) t)) ≤
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)

/-- **Corollary 4 with strong convexity-concavity.** With `0 < μ ≤ L`, use `E = ε₀ / 4` and
`Δ_t = min {(t + 2)⁻², μ / (16 L)}` in the constrained stopping test. The gap of the played
points satisfies the strongly convex-concave rate of Theorem 3, with no global gradient
bound in the rule. -/
def RIODACompositeStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L ε₀ : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (za zx : ℕ → ℕ → M) (zb zy : ℕ → ℕ → N) (τ : ℕ → ℕ), GConvexSet X → GConvexSet Y →
      0 < μ → μ ≤ L → 0 < ε₀ → StronglyConvexConcaveOn X Y f gx gy μ →
      SaddleLipschitzOn X Y gx gy L → IsSaddlePointOn X Y f xs ys → x 0 ∈ X → y 0 ∈ Y →
      (∀ t, IsCompositeRIODARound X Y f gx gy L (τ t) (x t) (y t) (qx t) (px t) (qy t) (py t)
        (za t) (zx t) (zb t) (zy t)) →
      (∀ t, x (t + 1) = zx t (τ t + 1) ∧ y (t + 1) = zy t (τ t + 1)) →
      (∀ t : ℕ, riodaCompositeThreshold L κmin
        (max ‖gx (za t (τ t + 1)) (y t)‖ ‖gy (x t) (zb t (τ t + 1))‖)
        (ε₀ / 4) (min ((((t : ℝ) + 2) ^ 2)⁻¹) (μ / (16 * L))) ≤ 4 ^ τ t) →
      let A₀ := dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2
      let r := (1 + μ / (16 * L))⁻¹
      let gap := fun t => f (za t (τ t + 1)) ys - f xs (zb t (τ t + 1))
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ r ^ t * A₀ + ε₀ / (8 * L)) ∧
        (∀ t, gap t ≤ 2 * L * (r ^ t * A₀) + 5 * ε₀ / 16) ∧
        ∀ t : ℕ, 17 * L * Real.log (4 * L * A₀ / ε₀) ≤ ((t : ℝ) + 1) * μ → gap t ≤ ε₀

/-- **Corollary 6 with strong convexity-concavity.** With `0 < μ ≤ L`, use `c = 8 L / μ` and
the distance from the secondary points to the played points in the unconstrained stopping
test. All inner iterates stay within `5 R` of the saddle point and the strongly convex-concave
rate of Theorem 5 holds. The rule does not need `R`. -/
def RIODAUnconstrainedCompositeStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] {N : Type u'}
    [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] [HasExpMap N S] (κmin κmax : ℝ),
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → CosineUpper N κmin →
    CosineLower N κmax → HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L R : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (za zx : ℕ → ℕ → M) (zb zy : ℕ → ℕ → N) (τ : ℕ → ℕ), GConvexSet X → GConvexSet Y →
      0 < μ → μ ≤ L → 0 < R → StronglyConvexConcaveOn X Y f gx gy μ →
      SaddleLipschitzOn X Y gx gy L → IsSaddlePointOn X Y f xs ys →
      Metric.closedBall xs (3 * R) ⊆ X → Metric.closedBall ys (3 * R) ⊆ Y → x 0 ∈ X → y 0 ∈ Y →
      (∀ t, IsCompositeRIODARound X Y f gx gy L (τ t) (x t) (y t) (qx t) (px t) (qy t) (py t)
        (za t) (zx t) (zb t) (zy t)) →
      (∀ t, x (t + 1) = zx t (τ t + 1) ∧ y (t + 1) = zy t (τ t + 1)) →
      (∀ t, riodaUnconstrainedCompositeThreshold κmin
        (max (dist (x t) (za t (τ t + 1))) (dist (y t) (zb t (τ t + 1))))
        (8 * L / μ) ≤ 4 ^ τ t) →
      let A₀ := dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2
      let r := (1 + μ / (16 * L))⁻¹
      let gap := fun t => f (za t (τ t + 1)) ys - f xs (zb t (τ t + 1))
      A₀ ≤ R ^ 2 →
      (∀ t s, dist (za t s) xs ≤ 4 * R ∧ dist (zb t s) ys ≤ 4 * R ∧
          dist (zx t s) xs ≤ 5 * R ∧ dist (zy t s) ys ≤ 5 * R) ∧
        (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ r ^ t * A₀) ∧
        (∀ t, gap t ≤ 2 * L * (r ^ t * A₀)) ∧
        (∀ (ε₀ : ℝ) (t : ℕ), 0 < ε₀ → 17 * L * Real.log (2 * L * A₀ / ε₀) ≤ (t : ℝ) * μ →
          gap t ≤ ε₀) ∧
        ∀ (ε₀ : ℝ) (t : ℕ), 0 < ε₀ → 2 * μ / L ≤ Real.log (2 * L * R ^ 2 / ε₀) →
          17 * L * Real.log (2 * L * R ^ 2 / ε₀) ≤ ((t : ℝ) + 1) * μ → gap t ≤ ε₀

/-- **The stopping test for RIOD is eventually met.** A sufficient threshold is obtained by
using `‖gh x‖ + L D` in place of `‖gh (z (τ + 1))‖`. It is independent of `τ`, so a finite
number of steps suffices, without knowing a bound on the gradients on the whole set. -/
def RIODCompositeStopping : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (X : Set M) (gh : ∀ x, T x)
    (η L κ D : ℝ) (x : M) (z : ℕ → M) (t : ℕ),
    0 < η → 0 < L → κ ≤ 0 → x ∈ X → (∀ a ∈ X, dist a x ≤ D) →
    GLipschitzGradOn X gh L → IsCompositeProxRun X gh L η x z →
    let θ := min (1 / (4 * L * η)) (1 / 2)
    let B := riodCompositeThreshold η L κ D (‖gh x‖ + L * D) t
    (∃ τ : ℕ, B ≤ θ * τ) ∧
      ∀ τ : ℕ, B ≤ θ * τ → riodCompositeThreshold η L κ D ‖gh (z (τ + 1))‖ t ≤ θ * τ

/-- **The stopping tests for RIODA are eventually met.** With `G₀` the larger norm of the
partial gradients at `(x, y)`, one may use `3 G₀/2` in the constrained threshold and `G₀/(2L)`
in the unconstrained threshold. These bounds require neither a global gradient bound nor a
bound on the distance to the saddle point. The loss runs can be taken after the hint runs. -/
def RIODACompositeStopping : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineLower M κmax → CosineLower N κmax →
    κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L E Δ c : ℝ) (x : M) (y : N) (qx : M) (qy : N) (za : ℕ → M) (zb : ℕ → N),
      GConvexSet X → GConvexSet Y → 0 < L → 0 < E → 0 < Δ → 1 ≤ c → x ∈ X → y ∈ Y →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsProximalPoint X (fun a => f a y) (1 / (4 * L)) x qx →
      IsProximalPoint Y (fun b => -f x b) (1 / (4 * L)) y qy →
      IsCompositeProxRun X (fun a => gx a y) L (1 / (4 * L)) x za →
      IsCompositeProxRun Y (fun b => -gy x b) L (1 / (4 * L)) y zb →
      let G₀ := max ‖gx x y‖ ‖gy x y‖
      let B := riodaCompositeThreshold L κmin (3 / 2 * G₀) E Δ
      let B' := riodaUnconstrainedCompositeThreshold κmin (G₀ / (2 * L)) c
      (∃ τ : ℕ, max B B' ≤ (4 : ℝ) ^ τ) ∧
        (∀ τ : ℕ, B ≤ 4 ^ τ →
          riodaCompositeThreshold L κmin (max ‖gx (za (τ + 1)) y‖ ‖gy x (zb (τ + 1))‖) E Δ ≤
            4 ^ τ) ∧
        (∀ τ : ℕ, B' ≤ 4 ^ τ →
          riodaUnconstrainedCompositeThreshold κmin (max (dist x (za (τ + 1)))
            (dist y (zb (τ + 1)))) c ≤ 4 ^ τ)

/-- **Proposition 11.** Let `f` be `L`-smooth with an `L`-Lipschitz gradient on the closed ball
of radius `2 d(xb, xs)` around a point `xs` with `grad xs = 0` that minimizes `f` over the
ball. The gradient step `xp` from `xb` with step size `1 / L` lies in the ball, and
`‖grad xb‖² / (2 L) ≤ f(xb) - f(xp) ≤ f(xb) - f(xs)`. -/
def GradientGap : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (f : M → ℝ) (grad : ∀ x, T x)
    (L : ℝ) (xs xb xp : M), 0 < L →
    GSmoothOn (Metric.closedBall xs (2 * dist xb xs)) f grad L →
    GLipschitzGradOn (Metric.closedBall xs (2 * dist xb xs)) grad L → grad xs = 0 →
    (∀ y ∈ Metric.closedBall xs (2 * dist xb xs), f xs ≤ f y) →
    logMap xb xp = -((1 / L) • grad xb) →
    xp ∈ Metric.closedBall xs (2 * dist xb xs) ∧
      1 / (2 * L) * ‖grad xb‖ ^ 2 ≤ f xb - f xp ∧ f xb - f xp ≤ f xb - f xs

/-! ### In hyperbolic space -/

/-- **Theorem 3 in hyperbolic spaces.** Let `V` and `W` be real inner product spaces and
`s, s' > 0`, so that `Scaled s (Hyperbolic V)` and `Scaled s' (Hyperbolic W)` are hyperbolic
spaces of curvature `-1/s²` and `-1/s'²`, and let `κ` be at most both curvatures. Let `f` be
convex-concave on `X × Y` with `L`-Lipschitz partial gradients and a saddle point `(xs, ys)`.
For a run of RIODA with `η = 1 / (4 L)` and the precisions of the algorithm for the curvature
bound `κ` and the target accuracy `ε₀`, the uniform geodesic averages of the played points
satisfy `(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀ + ε₀ / 4` with
`A₀ = d(x_0, xs)² + d(y_0, ys)²`, and `f(ā_t, ys) - f(xs, b̄_t) ≤ ε₀` as soon as
`t + 1 ≥ 8 L A₀ / ε₀`. There is no hypothesis on the geometry. -/
def RIODAHyperbolicSpace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type u'}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (s s' : ℝ) [Fact (0 < s)] [Fact (0 < s')]
    (κ : ℝ), κ ≤ -(1 / s ^ 2) → κ ≤ -(1 / s' ^ 2) →
    ∀ (X : Set (Scaled s (Hyperbolic V))) (Y : Set (Scaled s' (Hyperbolic W)))
      (f : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → ℝ)
      (gx : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → V)
      (gy : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → W) (L G ε₀ : ℝ)
      (xs : Scaled s (Hyperbolic V)) (ys : Scaled s' (Hyperbolic W))
      (x : ℕ → Scaled s (Hyperbolic V)) (y : ℕ → Scaled s' (Hyperbolic W))
      (qx px : ℕ → Scaled s (Hyperbolic V)) (qy py : ℕ → Scaled s' (Hyperbolic W))
      (a : ℕ → Scaled s (Hyperbolic V)) (b : ℕ → Scaled s' (Hyperbolic W)),
      GConvexSet X → GConvexSet Y → 0 < L → 0 < ε₀ →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecision L κ G (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹)) x y qx px qy py a b →
      (∀ t, ‖gx (a t) (y t)‖ ≤ G) → (∀ t, ‖gy (x t) (b t)‖ ≤ G) →
      (∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
          f xs (geodesicAverage (fun _ => 1) b t)) ≤
        4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / 4) ∧
        ∀ t : ℕ, 8 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) ≤ ε₀ * ((t : ℝ) + 1) →
          f (geodesicAverage (fun _ => 1) a t) ys - f xs (geodesicAverage (fun _ => 1) b t) ≤
            ε₀

/-- **Theorem 5 in hyperbolic spaces.** Let `V` and `W` be real inner product spaces,
`s, s' > 0`, and let `κ` be at most the curvatures `-1/s²` and `-1/s'²` of the hyperbolic
spaces `Scaled s (Hyperbolic V)` and `Scaled s' (Hyperbolic W)`. Let `X` and `Y` be
geodesically convex sets in them, for instance the whole spaces, let `f` be convex-concave on
`X × Y` with `L`-Lipschitz partial gradients and a saddle point `(xs, ys)`, let
`A₀ = d(x_0, xs)² + d(y_0, ys)² ≤ R²`, and let `X` and `Y` contain the closed balls of radius
`3 R` around `xs` and `ys`. For a run of RIODA with `η = 1 / (4 L)` and the precisions of the
algorithm for unconstrained problems, the played points satisfy `d(a_t, xs) ≤ 3 R` and
`d(b_t, ys) ≤ 3 R`, and their uniform geodesic averages satisfy
`(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀`. There is no hypothesis on the geometry. -/
def RIODAUnconstrainedHyperbolicSpace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type u'}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (s s' : ℝ) [Fact (0 < s)] [Fact (0 < s')]
    (κ : ℝ), κ ≤ -(1 / s ^ 2) → κ ≤ -(1 / s' ^ 2) →
    ∀ (X : Set (Scaled s (Hyperbolic V))) (Y : Set (Scaled s' (Hyperbolic W)))
      (f : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → ℝ)
      (gx : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → V)
      (gy : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → W) (L R : ℝ)
      (xs : Scaled s (Hyperbolic V)) (ys : Scaled s' (Hyperbolic W))
      (x : ℕ → Scaled s (Hyperbolic V)) (y : ℕ → Scaled s' (Hyperbolic W))
      (qx px : ℕ → Scaled s (Hyperbolic V)) (qy py : ℕ → Scaled s' (Hyperbolic W))
      (a : ℕ → Scaled s (Hyperbolic V)) (b : ℕ → Scaled s' (Hyperbolic W)),
      GConvexSet X → GConvexSet Y → 0 < L → 0 < R → StronglyConvexConcaveOn X Y f gx gy 0 →
      SaddleLipschitzOn X Y gx gy L → IsSaddlePointOn X Y f xs ys →
      Metric.closedBall xs (3 * R) ⊆ X → Metric.closedBall ys (3 * R) ⊆ Y →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecisionUnconstrained L κ R (2 * ((t : ℝ) + 2) ^ 2)) x y qx px qy py a
        b →
      dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2 →
      (∀ t, dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R) ∧
        ∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
            f xs (geodesicAverage (fun _ => 1) b t)) ≤
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)

/-- **Saddle points exist on compact sets.** Let `X` and `Y` be compact and geodesically convex
with points `x₀ ∈ X` and `y₀ ∈ Y`, and let `f` be convex-concave on `X × Y` with partial
gradients `gx`, `gy` and modulus `μ ≥ 0`, lower semicontinuous in `x` on `X` and upper
semicontinuous in `y` on `Y`. Then `f` has a saddle point on `X × Y`. -/
def SaddleExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x)
    (gy : M → ∀ y : N, S y) (μ : ℝ) (x₀ : M) (y₀ : N), GConvexSet X → GConvexSet Y →
    IsCompact X → IsCompact Y → x₀ ∈ X → y₀ ∈ Y → 0 ≤ μ → StronglyConvexConcaveOn X Y f gx gy μ →
    (∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X) →
    (∀ x ∈ X, UpperSemicontinuousOn (f x) Y) → ∃ xs ys, IsSaddlePointOn X Y f xs ys

end Lemmata.RiemannianOptimism
