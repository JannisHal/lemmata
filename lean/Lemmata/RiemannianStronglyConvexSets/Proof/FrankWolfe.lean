module

public import Lemmata.RiemannianStronglyConvexSets.Proof.Sublevel

@[expose] public section

/-!
# The Riemannian Frank–Wolfe algorithm

One step of the algorithm moves from `x` towards a point `v` of `C` that minimizes
`⟪grad x, log_x ·⟫` on `C`, by the short step that minimizes the quadratic upper model on
`[0, 1]`. Under the Riemannian scaling inequality and a lower bound `c` on the gradient norm on
`C`, the primal gap contracts by `max (1/2) (1 - α c / (2 L))` in every step.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **A Frank–Wolfe step with a quadratic gap bound.** If `C` is geodesically convex, `f` is
convex and `L`-smooth on `C`, `x*` minimizes `f` on `C`, and the Frank–Wolfe gap of the step
satisfies `-⟪grad x, log_x v⟫ ≥ β d(x, v)²` with `β ≥ 0`, then
`f(x') - f(x*) ≤ max (1/2) (1 - β / (2 L)) (f(x) - f(x*))`. -/
theorem rfw_step_of_gap {C : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L β : ℝ} (hC : GConvexSet C)
    (hf : GConvexOn C f grad) (hs : GSmoothOn C f grad L) (hL : 0 < L) (hβ : 0 ≤ β) {xstar : M}
    (hxstar : xstar ∈ C) (hmin : ∀ y ∈ C, f xstar ≤ f y) {x v x' : M} (hx : x ∈ C)
    (hstep : IsRFWStep C grad L x v x') (hsc : β * dist x v ^ 2 ≤ -⟪grad x, logMap x v⟫) :
    f x' - f xstar ≤ max (1 / 2) (1 - β / (2 * L)) * (f x - f xstar) := by
  obtain ⟨hv, hlmo, s, hs01, rfl, hopt⟩ := hstep
  set g := ⟪grad x, logMap x v⟫ with hg
  set D := dist x v with hD
  set h := f x - f xstar with hh
  have h0 : 0 ≤ h := sub_nonneg.mpr (hmin x hx)
  have hsm : f (geodesic x v s) ≤ f x + s * g + s ^ 2 * (L / 2) * D ^ 2 := by
    have := hs x hx _ (hC x hx v hv s hs01)
    rw [logMap_geodesic x v hs01, real_inner_smul_right, dist_left_geodesic x v hs01] at this
    nlinarith
  have hgap : h ≤ -g := by
    have h1 := hlmo xstar hxstar
    have h2 := hf x hx xstar hxstar
    linarith
  have key : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      f (geodesic x v s) - f xstar ≤ h * (1 - σ / 2) + σ / 2 * D ^ 2 * (L * σ - β) := by
    intro σ hσ
    have := hopt σ hσ
    nlinarith [mul_le_mul_of_nonneg_left hgap (by linarith [hσ.1] : (0 : ℝ) ≤ σ / 2),
      mul_le_mul_of_nonneg_left hsc (by linarith [hσ.1] : (0 : ℝ) ≤ σ / 2)]
  rcases le_or_gt L β with hle | hlt
  · have := key 1 ⟨zero_le_one, le_rfl⟩
    have h3 : 1 / 2 * D ^ 2 * (L * 1 - β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    calc f (geodesic x v s) - f xstar ≤ h * (1 - 1 / 2) := by linarith
      _ = 1 / 2 * h := by ring
      _ ≤ max (1 / 2) (1 - β / (2 * L)) * h :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  · have hσ : β / L ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hβ hL.le, (div_le_one hL).mpr hlt.le⟩
    have := key _ hσ
    have h3 : L * (β / L) - β = 0 := by field_simp; ring
    rw [h3, mul_zero, add_zero] at this
    calc f (geodesic x v s) - f xstar ≤ h * (1 - β / L / 2) := this
      _ = (1 - β / (2 * L)) * h := by ring
      _ ≤ max (1 / 2) (1 - β / (2 * L)) * h :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h0

/-- **Linear convergence of a Frank–Wolfe step** under the Riemannian scaling inequality
(Theorem 7.1): if `C` is geodesically convex, `f` is convex and `L`-smooth on `C`, `x*` minimizes
`f` on `C`, `‖grad‖ ≥ c` on `C` and the scaling inequality holds with `α`, then a step from
`x ∈ C` gives `f(x') - f(x*) ≤ max (1/2) (1 - α c / (2 L)) (f(x) - f(x*))`. -/
theorem rfw_step {C : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L α c : ℝ} (hC : GConvexSet C)
    (hf : GConvexOn C f grad) (hs : GSmoothOn C f grad L) (hL : 0 < L) (hα : 0 ≤ α)
    (hc : 0 ≤ c) (hgrad : ∀ x ∈ C, c ≤ ‖grad x‖) (hscal : ScalingInequality C α) {xstar : M}
    (hxstar : xstar ∈ C) (hmin : ∀ y ∈ C, f xstar ≤ f y) {x v x' : M} (hx : x ∈ C)
    (hstep : IsRFWStep C grad L x v x') :
    f x' - f xstar ≤ max (1 / 2) (1 - α * c / (2 * L)) * (f x - f xstar) := by
  refine rfw_step_of_gap hC hf hs hL (mul_nonneg hα hc) hxstar hmin hx hstep ?_
  obtain ⟨hv, hlmo, -⟩ := hstep
  have h1 := hscal x hx (-grad x) v hv (fun z hz => by
    rw [inner_neg_left, inner_neg_left, neg_le_neg_iff]; exact hlmo z hz)
  rw [norm_neg, norm_logMap, inner_neg_left] at h1
  have h2 : α * c * dist x v ^ 2 ≤ α * ‖grad x‖ * dist x v ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrad x hx) hα) (sq_nonneg _)
  linarith

/-- **Linear convergence of the Riemannian Frank–Wolfe algorithm** (Theorem 7.1): along every run
from a point of `C`, `f(x_n) - f(x*) ≤ max (1/2) (1 - α c / (2 L))ⁿ (f(x_0) - f(x*))`. -/
theorem rfw_linear {C : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L α c : ℝ} (hC : GConvexSet C)
    (hf : GConvexOn C f grad) (hs : GSmoothOn C f grad L) (hL : 0 < L) (hα : 0 ≤ α)
    (hc : 0 ≤ c) (hgrad : ∀ x ∈ C, c ≤ ‖grad x‖) (hscal : ScalingInequality C α) {xstar : M}
    (hxstar : xstar ∈ C) (hmin : ∀ y ∈ C, f xstar ≤ f y) {x : ℕ → M} (hx0 : x 0 ∈ C)
    (hrun : ∀ n, ∃ v, IsRFWStep C grad L (x n) v (x (n + 1))) (n : ℕ) :
    x n ∈ C ∧ f (x n) - f xstar ≤ max (1 / 2) (1 - α * c / (2 * L)) ^ n * (f (x 0) - f xstar) := by
  induction n with
  | zero => simp [hx0]
  | succ n ih =>
    obtain ⟨v, hv⟩ := hrun n
    have hmem : x (n + 1) ∈ C := by
      obtain ⟨hvC, -, s, hs01, he, -⟩ := hv
      rw [he]; exact hC _ ih.1 v hvC s hs01
    refine ⟨hmem, ?_⟩
    have h1 := rfw_step hC hf hs hL hα hc hgrad hscal hxstar hmin ih.1 hv
    have hq : 0 ≤ max (1 / 2) (1 - α * c / (2 * L)) := le_max_of_le_left (by norm_num)
    calc f (x (n + 1)) - f xstar ≤ max (1 / 2) (1 - α * c / (2 * L)) * (f (x n) - f xstar) := h1
      _ ≤ max (1 / 2) (1 - α * c / (2 * L)) *
          (max (1 / 2) (1 - α * c / (2 * L)) ^ n * (f (x 0) - f xstar)) :=
          mul_le_mul_of_nonneg_left ih.2 hq
      _ = max (1 / 2) (1 - α * c / (2 * L)) ^ (n + 1) * (f (x 0) - f xstar) := by ring

end Lemmata.RiemannianStronglyConvexSets
