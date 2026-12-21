module

public import Lemmata.RiemannianGD.Defs

@[expose] public section

/-!
# Existence of proximal points, projections and composite steps on compact sets

On a compact set the minimization problems that the methods take as given have solutions.
For proximal points and projections lower semicontinuity of the objective suffices; for the
composite step the linear term needs a continuous logarithm, which the lower cosine inequality
with nonpositive curvature provides.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Proximal points exist on compact sets.** If `X` is compact and nonempty and `h` is lower
semicontinuous on `X`, then for every `η` and every `z` there is a proximal point of `z`
for `h` on `X`. -/
theorem proximal_exists {X : Set M} (hX : IsCompact X) (hne : X.Nonempty) {h : M → ℝ}
    (hh : LowerSemicontinuousOn h X) (η : ℝ) (z : M) :
    ∃ p, IsProximalPoint X h η z p := by
  have hc : LowerSemicontinuousOn (fun y => h y + dist y z ^ 2 / (2 * η)) X :=
    hh.add (ContinuousOn.lowerSemicontinuousOn (Continuous.continuousOn (by fun_prop)))
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hX
  exact ⟨p, hp, fun y hy => hmin hy⟩

/-- **Projections exist on compact sets.** -/
theorem projection_exists {X : Set M} (hX : IsCompact X) (hne : X.Nonempty) (x : M) :
    ∃ p, IsProjection X x p := by
  obtain ⟨p, hp, hmin⟩ := hX.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
  exact ⟨p, hp, fun y hy => hmin hy⟩

/-- Under the lower cosine inequality with `κ ≤ 0` the logarithm at a point is
`1`-Lipschitz, so the linear term of a composite model is continuous. -/
theorem continuous_inner_logMap {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) (x : M) (v : T x) :
    Continuous fun y => ⟪v, logMap x y⟫ := by
  have hlip : LipschitzWith 1 (logMap x) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact hL.norm_logMap_sub_le hκ x a b
  exact continuous_const.inner hlip.continuous

/-- **Composite steps exist on compact sets.** Let the lower cosine inequality hold for some
`κ ≤ 0`. If `X` is compact and nonempty and `g` is lower semicontinuous on `X`, then for every
point `x`, every gradient field and every `L` there is a composite step from `x`. -/
theorem composite_exists {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) {X : Set M}
    (hX : IsCompact X) (hne : X.Nonempty) (gf : ∀ x, T x) {g : M → ℝ}
    (hg : LowerSemicontinuousOn g X) (L : ℝ) (x : M) :
    ∃ x', IsCompositeStep X gf g L x x' := by
  have hc : LowerSemicontinuousOn
      (fun y => ⟪gf x, logMap x y⟫ + L / 2 * dist x y ^ 2 + g y) X :=
    (ContinuousOn.lowerSemicontinuousOn (Continuous.continuousOn ((continuous_inner_logMap hL hκ x (gf x)).add
      (continuous_const.mul ((continuous_const.dist continuous_id).pow 2))))).add hg
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hX
  exact ⟨p, hp, fun y hy => hmin hy⟩

end Lemmata.RiemannianGD
