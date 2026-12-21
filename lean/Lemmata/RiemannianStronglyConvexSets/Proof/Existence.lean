module

public import Lemmata.RiemannianStronglyConvexSets.Proof.FrankWolfe

@[expose] public section

/-!
# Oracle answers and minimizers on compact sets

The paper takes the answers of the linear minimization oracle and the minimizer `x*` from
compactness. On a compact set the oracle has an answer whenever the logarithm at the current
point is continuous on the set, which holds in nonpositive curvature, and a convex smooth
function attains its minimum because the two first-order bounds make it continuous. So on a
compact set runs of the Riemannian Frank–Wolfe algorithm exist and Theorem 7.1 applies to them.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- A convex smooth function is continuous on its set: near `x` the two first-order bounds
give `|f(y) - f(x)| ≤ ‖∇f(x)‖ d(x, y) + |L| d(x, y)²/2`. -/
theorem continuousOn_of_convex_smooth {C : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L : ℝ}
    (hf : GConvexOn C f grad) (hs : GSmoothOn C f grad L) : ContinuousOn f C := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set G := ‖grad x‖ with hGdef
  have hG : 0 ≤ G := norm_nonneg _
  have hK : 0 < G + |L| + 1 := by positivity
  refine ⟨min 1 (ε / (G + |L| + 1)), lt_min one_pos (div_pos hε hK), fun {y} hy hyx => ?_⟩
  have h1 := hf x hx y hy
  have h2 := hs x hx y hy
  have hi : |⟪grad x, logMap x y⟫| ≤ G * dist x y := by
    have := abs_real_inner_le_norm (grad x) (logMap x y)
    rwa [norm_logMap] at this
  have hd : dist x y < min 1 (ε / (G + |L| + 1)) := by rwa [dist_comm]
  set d := dist x y with hddef
  have hd0 : 0 ≤ d := dist_nonneg
  have hd1 : d ≤ 1 := hd.le.trans (min_le_left _ _)
  have hd2 : d < ε / (G + |L| + 1) := hd.trans_le (min_le_right _ _)
  have hlt : (G + |L| + 1) * d < ε := by rwa [lt_div_iff₀ hK, mul_comm] at hd2
  have hL2 : L / 2 * d ^ 2 ≤ |L| * d := by
    have e1 : L / 2 * d ^ 2 ≤ |L| * d ^ 2 := by
      nlinarith [le_abs_self L, abs_nonneg L, sq_nonneg d]
    have e2 : |L| * d ^ 2 ≤ |L| * d := by
      have : d ^ 2 ≤ d := by nlinarith
      exact mul_le_mul_of_nonneg_left this (abs_nonneg L)
    linarith
  have hab := abs_le.mp hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [abs_nonneg L]

/-- **Minimizers exist on compact sets.** A convex `L`-smooth function attains its minimum on
a nonempty compact set. -/
theorem minimizer_exists {C : Set M} (hC : IsCompact C) (hne : C.Nonempty) {f : M → ℝ}
    {grad : ∀ x, T x} {L : ℝ} (hf : GConvexOn C f grad) (hs : GSmoothOn C f grad L) :
    ∃ xstar ∈ C, ∀ y ∈ C, f xstar ≤ f y := by
  obtain ⟨xstar, hx, hmin⟩ := hC.exists_isMinOn hne (continuousOn_of_convex_smooth hf hs)
  exact ⟨xstar, hx, fun y hy => isMinOn_iff.mp hmin y hy⟩

/-- **The oracle has an answer on compact sets.** If the logarithm at `x` is continuous on the
nonempty compact set `C`, then for every tangent vector `w` some `v ∈ C` minimizes
`⟪w, log_x ·⟫` on `C`. -/
theorem lmo_exists {C : Set M} (hC : IsCompact C) (hne : C.Nonempty) {x : M} (w : T x)
    (hcont : ContinuousOn (logMap x) C) :
    ∃ v ∈ C, ∀ z ∈ C, ⟪w, logMap x v⟫ ≤ ⟪w, logMap x z⟫ := by
  obtain ⟨v, hv, hmin⟩ := hC.exists_isMinOn hne
    (ContinuousOn.inner (𝕜 := ℝ) (continuousOn_const (c := w)) hcont)
  exact ⟨v, hv, fun z hz => isMinOn_iff.mp hmin z hz⟩

/-- **Frank–Wolfe steps exist on compact sets.** If the logarithm at `x` is continuous on the
nonempty compact set `C`, there is a Frank–Wolfe step from `x`, for every gradient field and
every `L`. The short step minimizes a continuous function on `[0, 1]`. -/
theorem rfw_step_exists {C : Set M} (hC : IsCompact C) (hne : C.Nonempty) (grad : ∀ x, T x)
    (L : ℝ) {x : M} (hcont : ContinuousOn (logMap x) C) : ∃ v x', IsRFWStep C grad L x v x' := by
  obtain ⟨v, hv, hmin⟩ := lmo_exists hC hne (grad x) hcont
  have hq : Continuous fun σ : ℝ =>
      σ * ⟪grad x, logMap x v⟫ + σ ^ 2 * (L / 2) * dist x v ^ 2 := by fun_prop
  obtain ⟨s, hs, hsmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hq.continuousOn
  exact ⟨v, geodesic x v s, hv, hmin, s, hs, rfl, fun σ hσ => isMinOn_iff.mp hsmin σ hσ⟩

/-- **Runs exist on compact sets.** If the logarithm at every point is continuous on the
nonempty compact set `C`, there is a run of Frank–Wolfe steps from every point. -/
theorem rfw_run_exists {C : Set M} (hC : IsCompact C) (hne : C.Nonempty) (grad : ∀ x, T x)
    (L : ℝ) (hcont : ∀ x, ContinuousOn (logMap x) C) (x₀ : M) :
    ∃ x : ℕ → M, x 0 = x₀ ∧ ∀ n, ∃ v, IsRFWStep C grad L (x n) v (x (n + 1)) := by
  choose v next hstep using fun y => rfw_step_exists hC hne grad L (hcont y)
  exact ⟨fun n => Nat.rec x₀ (fun _ y => next y) n, rfl, fun n => ⟨v _, hstep _⟩⟩

/-- **In nonpositive curvature the logarithm is continuous**: under the lower cosine inequality
with `κ ≤ 0` it is `1`-Lipschitz. -/
theorem continuous_logMap_of_nonpos {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) (x : M) :
    Continuous (logMap x) :=
  (LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact hL.norm_logMap_sub_le hκ x a b).continuous

/-- **Theorem 7.1 on compact sets.** Let `C` be nonempty, compact and geodesically convex, and
let the logarithm at every point be continuous on `C`. Under the other hypotheses of Theorem
7.1 there is a minimizer `x*` of `f` on `C` and, from every point of `C`, a run of Frank–Wolfe
steps, and it converges linearly. -/
theorem rfw_linear_compact {C : Set M} (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : GConvexSet C) {f : M → ℝ} {grad : ∀ x, T x} {L α c : ℝ}
    (hf : GConvexOn C f grad) (hs : GSmoothOn C f grad L) (hL : 0 < L) (hα : 0 ≤ α)
    (hc : 0 ≤ c) (hgrad : ∀ x ∈ C, c ≤ ‖grad x‖) (hscal : ScalingInequality C α)
    (hcont : ∀ x, ContinuousOn (logMap x) C) {x₀ : M} (hx₀ : x₀ ∈ C) :
    ∃ xstar ∈ C, (∀ y ∈ C, f xstar ≤ f y) ∧ ∃ x : ℕ → M, x 0 = x₀ ∧
      (∀ n, ∃ v, IsRFWStep C grad L (x n) v (x (n + 1))) ∧
      ∀ n, f (x n) - f xstar ≤ max (1 / 2) (1 - α * c / (2 * L)) ^ n * (f x₀ - f xstar) := by
  obtain ⟨xstar, hxs, hmin⟩ := minimizer_exists hC hne hf hs
  obtain ⟨x, hx0, hrun⟩ := rfw_run_exists hC hne grad L hcont x₀
  refine ⟨xstar, hxs, hmin, x, hx0, hrun, fun n => ?_⟩
  have h := (rfw_linear hconv hf hs hL hα hc hgrad hscal hxs hmin (hx0 ▸ hx₀) hrun n).2
  rwa [hx0] at h

end Lemmata.RiemannianStronglyConvexSets
