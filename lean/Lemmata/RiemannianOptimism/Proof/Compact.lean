module

public import Lemmata.RiemannianOptimism.Defs
public import Lemmata.RiemannianMinMax.Main

@[expose] public section

/-!
# Saddle points exist on compact sets

The convex-concave theorems take a saddle point as a hypothesis. On compact geodesically
convex sets one exists by the geodesic Sion theorem of the entry on Riemannian min-max
optimization.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type*} [MetricSpace N]
  {S : N → Type*} [∀ y, NormedAddCommGroup (S y)] [∀ y, InnerProductSpace ℝ (S y)]
  [GeodesicSpace N S]

/-- **Saddle points exist on compact sets.** Let `X` and `Y` be compact, nonempty and
geodesically convex, let `f` be convex-concave on `X × Y` with partial gradients `gx`, `gy`
(modulus `μ ≥ 0`), lower semicontinuous in `x` on `X` and upper semicontinuous in `y` on `Y`.
Then `f` has a saddle point on `X × Y`. -/
theorem saddle_exists {X : Set M} {Y : Set N} {f : M → N → ℝ} {gx : ∀ x : M, N → T x}
    {gy : M → ∀ y : N, S y} {μ : ℝ} (hX : GConvexSet X) (hY : GConvexSet Y)
    (hXc : IsCompact X) (hYc : IsCompact Y) {x₀ : M} (hx₀ : x₀ ∈ X) {y₀ : N} (hy₀ : y₀ ∈ Y)
    (hμ : 0 ≤ μ) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlx : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X)
    (huy : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y) :
    ∃ xs ys, IsSaddlePointOn X Y f xs ys := by
  have hcc : ConvexConcaveOn X Y f :=
    ⟨fun y hy => ((hf.1 y hy).stronglyGeodesicallyConvexOn hX).geodesicallyConvexOn hμ,
      fun x hx => ((hf.2 x hx).stronglyGeodesicallyConvexOn hY).geodesicallyConvexOn hμ⟩
  exact Lemmata.RiemannianMinMax.geodesic_sion_convex_concave hX hY hcc hlx huy hx₀ hy₀
    (Or.inl hXc) (Or.inl hYc)

end Lemmata.RiemannianOptimism
