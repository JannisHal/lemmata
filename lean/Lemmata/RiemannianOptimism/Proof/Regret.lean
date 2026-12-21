module

public import Lemmata.RiemannianOptimism.Proof.Inexact
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# The regret of RIOD

The inequalities of the single steps are added. The squared distances to the comparator
telescope; for a moving comparator the change of the comparator is paid by the path length.
The errors of inexact updates are covered by the precision of the algorithm.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace
open Finset

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-! ### Telescoping -/

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- **Telescoping with a moving comparator.** If all the points lie in a set of diameter at
most `D`, then `∑_{t ≤ N} (d(x_t, u_t)² - d(x_{t+1}, u_t)²)` is at most
`d(x_0, u_0)² - d(x_{N+1}, u_N)² + 2 D ∑_{t < N} d(u_t, u_{t+1})`. -/
theorem sum_sq_dist_sub_le {X : Set M} {D : ℝ} (hD : ∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D)
    {x u : ℕ → M} (hx : ∀ t, x t ∈ X) (hu : ∀ t, u t ∈ X) (N : ℕ) :
    ∑ t ∈ range (N + 1), (dist (x t) (u t) ^ 2 - dist (x (t + 1)) (u t) ^ 2) ≤
      dist (x 0) (u 0) ^ 2 - dist (x (N + 1)) (u N) ^ 2 +
        2 * D * ∑ t ∈ range N, dist (u t) (u (t + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (fun t => dist (x t) (u t) ^ 2 - dist (x (t + 1)) (u t) ^ 2) (N + 1),
      sum_range_succ (fun t => dist (u t) (u (t + 1))) N]
    have h1 : dist (x (N + 1)) (u (N + 1)) ≤ dist (x (N + 1)) (u N) + dist (u N) (u (N + 1)) :=
      dist_triangle _ _ _
    have h2 := hD _ (hx (N + 1)) _ (hu (N + 1))
    have h3 := hD _ (hx (N + 1)) _ (hu N)
    have h4 : dist (x (N + 1)) (u (N + 1)) ^ 2 - dist (x (N + 1)) (u N) ^ 2 ≤
        2 * D * dist (u N) (u (N + 1)) := by
      nlinarith [dist_nonneg (x := x (N + 1)) (y := u (N + 1)),
        dist_nonneg (x := x (N + 1)) (y := u N), dist_nonneg (x := u N) (y := u (N + 1))]
    linarith

/-! ### Exact updates -/

/-- **The regret of RIOD with exact updates, for a fixed comparator.** -/
theorem riod_exact_regret_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X)
    {ℓ h : ℕ → M → ℝ} {g gh : ℕ → ∀ x, T x} {μ η : ℝ} {Lh : ℕ → ℝ} (hη : 0 < η) (hμ : 0 ≤ μ)
    (hℓ : ∀ t, StronglyGConvexOn X (ℓ t) (g t) μ) (hh : ∀ t, GSmoothOn X (h t) (gh t) (Lh t))
    {x a : ℕ → M} (hrun : IsExactRIODRun X ℓ h η x a) {u : M} (hu : u ∈ X) (N : ℕ) :
    ∑ t ∈ range N, (ℓ t (a t) - ℓ t u) + μ / 2 * ∑ t ∈ range N, dist (x (t + 1)) u ^ 2 ≤
      dist (x 0) u ^ 2 / (2 * η) +
        η / 2 * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2 := by
  have key : ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t u) +
      μ / 2 * ∑ t ∈ range N, dist (x (t + 1)) u ^ 2 ≤
        dist (x 0) u ^ 2 / (2 * η) - dist (x N) u ^ 2 / (2 * η) +
          η / 2 * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have h1 := riod_step_exact_norm hU hL hκ hX hη hμ (hℓ N) (hh N) (hrun.2 N).1
        (hrun.2 N).2 hu
      have h2 : 0 ≤ 1 / (2 * η) * dist (a N) (x N) ^ 2 := by positivity
      have h3 : 1 / (2 * η) * (dist (x N) u ^ 2 - (1 + μ * η) * dist (x (N + 1)) u ^ 2 -
          dist (a N) (x N) ^ 2) = dist (x N) u ^ 2 / (2 * η) -
            dist (x (N + 1)) u ^ 2 / (2 * η) - μ / 2 * dist (x (N + 1)) u ^ 2 -
              1 / (2 * η) * dist (a N) (x N) ^ 2 := by
        field_simp
        ring
      rw [h3] at h1
      linarith
  have h0 : 0 ≤ dist (x N) u ^ 2 / (2 * η) := by positivity
  linarith [key N]

/-- **The dynamic regret of RIOD with exact updates.** -/
theorem riod_exact_dynamic_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {D : ℝ}
    (hD : ∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D) {ℓ h : ℕ → M → ℝ} {g gh : ℕ → ∀ x, T x} {μ η : ℝ}
    {Lh : ℕ → ℝ} (hη : 0 < η) (hμ : 0 ≤ μ) (hℓ : ∀ t, StronglyGConvexOn X (ℓ t) (g t) μ)
    (hh : ∀ t, GSmoothOn X (h t) (gh t) (Lh t)) {x a : ℕ → M}
    (hrun : IsExactRIODRun X ℓ h η x a) {u : ℕ → M} (hu : ∀ t, u t ∈ X) (N : ℕ) :
    ∑ t ∈ range N, (ℓ t (a t) - ℓ t (u t)) +
        μ / 2 * ∑ t ∈ range N, dist (x (t + 1)) (u t) ^ 2 ≤
      (dist (x 0) (u 0) ^ 2 + 2 * D * ∑ t ∈ range (N - 1), dist (u t) (u (t + 1))) / (2 * η) +
        η / 2 * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2 := by
  have hx : ∀ t, x t ∈ X := by
    intro t
    cases t with
    | zero => exact hrun.1
    | succ t => exact (hrun.2 t).2.1
  have hstep : ∀ t, ℓ t (a t) - ℓ t (u t) + μ / 2 * dist (x (t + 1)) (u t) ^ 2 ≤
      η / 2 * ‖g t (a t) - gh t (a t)‖ ^ 2 +
        1 / (2 * η) * (dist (x t) (u t) ^ 2 - dist (x (t + 1)) (u t) ^ 2) := by
    intro t
    have h1 := riod_step_exact_norm hU hL hκ hX hη hμ (hℓ t) (hh t) (hrun.2 t).1
      (hrun.2 t).2 (hu t)
    have h2 : 0 ≤ 1 / (2 * η) * dist (a t) (x t) ^ 2 := by positivity
    have h3 : 1 / (2 * η) * (dist (x t) (u t) ^ 2 - (1 + μ * η) * dist (x (t + 1)) (u t) ^ 2 -
        dist (a t) (x t) ^ 2) = 1 / (2 * η) * (dist (x t) (u t) ^ 2 -
          dist (x (t + 1)) (u t) ^ 2) - μ / 2 * dist (x (t + 1)) (u t) ^ 2 -
            1 / (2 * η) * dist (a t) (x t) ^ 2 := by
      field_simp
      ring
    rw [h3] at h1
    linarith
  cases N with
  | zero => simp; positivity
  | succ N =>
    have h1 := sum_le_sum fun t (_ : t ∈ range (N + 1)) => hstep t
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h1
    have h2 := sum_sq_dist_sub_le hD hx hu N
    have h3 : 0 ≤ dist (x (N + 1)) (u N) ^ 2 := sq_nonneg _
    have h4 : 1 / (2 * η) * ∑ t ∈ range (N + 1),
        (dist (x t) (u t) ^ 2 - dist (x (t + 1)) (u t) ^ 2) ≤
        1 / (2 * η) * (dist (x 0) (u 0) ^ 2 + 2 * D * ∑ t ∈ range N, dist (u t) (u (t + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [Nat.add_sub_cancel]
    have h5 : (dist (x 0) (u 0) ^ 2 + 2 * D * ∑ t ∈ range N, dist (u t) (u (t + 1))) /
        (2 * η) = 1 / (2 * η) * (dist (x 0) (u 0) ^ 2 +
          2 * D * ∑ t ∈ range N, dist (u t) (u (t + 1))) := by ring
    rw [h5]
    linarith

/-! ### Inexact updates -/

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- The distance from the played point to the new point, in terms of the distances from the
exact proximal point `q` of the hint. -/
theorem sq_dist_played_le {e : ℝ} (he : 0 ≤ e) {x q a b : M}
    (haq : dist a q ^ 2 ≤ e * dist q x ^ 2) :
    dist a b ^ 2 ≤ (1 + 2 * e) * dist q b ^ 2 + (e + 1 / 2) * dist q x ^ 2 := by
  have h1 : dist a b ≤ dist a q + dist q b := dist_triangle a q b
  have h2 : 2 * dist a q * dist q b ≤ 2 * e * dist q b ^ 2 + dist q x ^ 2 / 2 := by
    have hsq : (2 * dist a q * dist q b) ^ 2 ≤
        (2 * e * dist q b ^ 2 + dist q x ^ 2 / 2) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right haq (sq_nonneg (dist q b)),
        sq_nonneg (2 * e * dist q b ^ 2 - dist q x ^ 2 / 2)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have h3 : dist a b ^ 2 ≤ (dist a q + dist q b) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  nlinarith

/-- **One step with inexact updates, the optimism term bounded.** If the constant of the error
terms and the relative precision satisfy `C + 2 η ε ≤ 1/4`, then
`ℓ(a) - ℓ(u) ≤ η ‖g(a) - gh(a)‖² + (d(x, u)² + (Δ - 1 - μηβ) d(b, u)²) / (2η) + E Δ / 2`. -/
theorem riod_step_norm_weighted {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκmin : κmin ≤ 0)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ h : M → ℝ} {g gh : ∀ x, T x}
    {μ L η ε Δ E β : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ) (hβ : β ≤ (1 + Δ) / (1 + 2 * Δ))
    (hℓ : StronglyGConvexOn X ℓ g μ) (hh : GConvexOn X h gh) (hlip : GLipschitzGradOn X gh L)
    {x q p a b u : M} (hstep : IsRIODStep X ℓ h η ε x q p a b) (hε : 0 ≤ ε)
    (hε4 : 2 * η * ε < 1 / 4) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hE : 0 < E) (hu : u ∈ X)
    (hC : riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ + 2 * η * ε ≤ 1 / 4) :
    ℓ a - ℓ u ≤ η * ‖g a - gh a‖ ^ 2 +
      1 / (2 * η) * (dist x u ^ 2 + (Δ - 1 - μ * η * β) * dist b u ^ 2) + E * Δ / 2 := by
  have h0 := riod_step_weighted hU hL hH hκmin hκ hX hη hμ hβ hℓ hh hlip hstep hε hε4 hΔ hΔ1 hE hu
  obtain ⟨hq, -, ha, -, hva, -⟩ := hstep
  have F2 := sq_dist_le_of_isProximalPoint hU hL hκ hX (hh.geodesicallyConvexOn hX) hη hq ha
    hva
  rw [dist_comm x q] at F2
  have he0 : 0 ≤ 2 * η * ε := by positivity
  have h1 := sq_dist_played_le (b := b) he0 F2
  have h2 : ⟪g a - gh a, -logMap a b⟫ ≤ ‖g a - gh a‖ * dist a b := by
    have := real_inner_le_norm (g a - gh a) (-logMap a b)
    rwa [norm_neg, norm_logMap] at this
  have h3 : ‖g a - gh a‖ * dist a b ≤
      η * ‖g a - gh a‖ ^ 2 + 1 / (2 * η) * (dist a b ^ 2 / 2) := by
    have h4 : η * ‖g a - gh a‖ ^ 2 + 1 / (2 * η) * (dist a b ^ 2 / 2) -
        ‖g a - gh a‖ * dist a b = (2 * η * ‖g a - gh a‖ - dist a b) ^ 2 / (4 * η) := by
      field_simp
      ring
    have h5 : 0 ≤ (2 * η * ‖g a - gh a‖ - dist a b) ^ 2 / (4 * η) := by positivity
    linarith
  have hc0 : 0 < 1 / (2 * η) := by positivity
  have h6 : 1 / (2 * η) * (dist a b ^ 2 / 2) ≤ 1 / (2 * η) *
      (((1 + 2 * (2 * η * ε)) * dist q b ^ 2 + (2 * η * ε + 1 / 2) * dist q x ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have h7 : 1 / (2 * η) *
      ((riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 3 / 4) * dist q b ^ 2 +
        (riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 1) * dist q x ^ 2) +
      1 / (2 * η) *
        (((1 + 2 * (2 * η * ε)) * dist q b ^ 2 + (2 * η * ε + 1 / 2) * dist q x ^ 2) / 2) ≤
      0 := by
    rw [← mul_add]
    refine mul_nonpos_of_nonneg_of_nonpos hc0.le ?_
    nlinarith [sq_nonneg (dist q b), sq_nonneg (dist q x),
      mul_nonneg he0 (sq_nonneg (dist q x))]
  linarith

/-- Compatibility specialization with the original coefficient. -/
theorem riod_step_norm_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκmin : κmin ≤ 0)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ h : M → ℝ} {g gh : ∀ x, T x}
    {μ L η ε Δ E : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ) (_hμη : μ * η ≤ 1)
    (hℓ : StronglyGConvexOn X ℓ g μ) (hh : GConvexOn X h gh) (hlip : GLipschitzGradOn X gh L)
    {x q p a b u : M} (hstep : IsRIODStep X ℓ h η ε x q p a b) (hε : 0 ≤ ε)
    (hε4 : 2 * η * ε < 1 / 4) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hE : 0 < E) (hu : u ∈ X)
    (hC : riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ + 2 * η * ε ≤ 1 / 4) :
    ℓ a - ℓ u ≤ η * ‖g a - gh a‖ ^ 2 +
      1 / (2 * η) * (dist x u ^ 2 + (Δ - 1 - μ * η / 2) * dist b u ^ 2) + E * Δ / 2 := by
  have hβ : (1:ℝ)/2 ≤ (1 + Δ) / (1 + 2 * Δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  simpa only [mul_one_div] using riod_step_norm_weighted hU hL hH hκmin hκ hX hη hμ hβ hℓ hh hlip
    hstep hε hε4 hΔ hΔ1 hE hu hC

/-- The arithmetic of the precision: with `e = 1 / (4 m)` and `S + 2 ≤ m`,
`e / (1 - 4 e) · S + e ≤ 1/4`. -/
theorem precision_real {m S : ℝ} (hm : 4 ≤ m) (hS : S + 2 ≤ m) :
    1 / (4 * m) / (1 - 4 * (1 / (4 * m))) * S + 1 / (4 * m) ≤ 1 / 4 := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have h1 : 1 / (4 * m) / (1 - 4 * (1 / (4 * m))) = 1 / (4 * (m - 1)) := by
    field_simp
  rw [h1, div_mul_eq_mul_div, one_mul, div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem riodPrecision_nonneg {η L κ D G : ℝ} (hη : 0 < η) (t : ℕ) :
    0 ≤ riodPrecision η L κ D G t := by
  rw [riodPrecision]
  have : (0 : ℝ) < max 4 (((t : ℝ) + 2) ^ 2 *
      (15 + 8 * η ^ 2 * L ^ 2 + 2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ))) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  positivity

/-- The relative precision is `1 / (4 m)` with the maximum `m` of the definition. -/
theorem two_mul_riodPrecision {η : ℝ} (hη : 0 < η) (L κ D G : ℝ) (t : ℕ) :
    2 * η * riodPrecision η L κ D G t = 1 / (4 * max 4 (((t : ℝ) + 2) ^ 2 *
      (15 + 8 * η ^ 2 * L ^ 2 + 2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ)))) := by
  have : (0 : ℝ) < max 4 (((t : ℝ) + 2) ^ 2 *
      (15 + 8 * η ^ 2 * L ^ 2 + 2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ))) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [riodPrecision]
  field_simp
  ring

theorem two_mul_riodPrecision_lt {η : ℝ} (hη : 0 < η) (L κ D G : ℝ) (t : ℕ) :
    2 * η * riodPrecision η L κ D G t < 1 / 4 := by
  rw [two_mul_riodPrecision hη]
  have h4 : (4 : ℝ) ≤ max 4 (((t : ℝ) + 2) ^ 2 *
      (15 + 8 * η ^ 2 * L ^ 2 + 2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ))) := le_max_left _ _
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **The precision of the algorithm covers the errors**: for the precision `ε_t` of RIOD, with
`Δ = (t + 2)⁻²` and `E = D² / η`, the constant of the error terms satisfies
`C + 2 η ε_t ≤ 1/4` whenever the gradient of the hint at the played point has norm at most
`G`. -/
theorem riodConstant_add_le {η L κ D G γ : ℝ} (hη : 0 < η) (hκ : κ ≤ 0) (hD : 0 < D)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ G) (t : ℕ) :
    riodConstant η L κ (2 * η * riodPrecision η L κ D G t) ((((t : ℝ) + 2) ^ 2)⁻¹)
      (D ^ 2 / η) γ + 2 * η * riodPrecision η L κ D G t ≤ 1 / 4 := by
  have hk : 0 ≤ -κ := by linarith
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hN : (1 : ℝ) ≤ ((t : ℝ) + 2) ^ 2 := by nlinarith
  have hD2 : 0 < (D ^ 2)⁻¹ := by positivity
  rw [two_mul_riodPrecision hη, riodConstant, inv_inv]
  refine precision_real (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  have h1 : 2 * η * γ ^ 2 * ((D ^ 2 / η)⁻¹ + 48 * -κ * η) =
      2 * η ^ 2 * γ ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ) := by
    field_simp
  have h2 : 2 * η ^ 2 * γ ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ) ≤
      2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ) := by
    have : γ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hγ0 hγ 2
    have h3 : 0 ≤ 2 * η ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ) := by positivity
    nlinarith
  rw [h1]
  have h4 : 0 ≤ 8 * η ^ 2 * L ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ ((t : ℝ) + 2) ^ 2),
    mul_nonneg (sub_nonneg.mpr hN) h4]

/-- **Theorem 7, strengthened.** No restriction on `μη`. The original precision
pays for a squared-distance term with coefficient `5μ/12` and permits a
round-dependent bound `G t` on the gradient of the hint at the played point. -/
theorem riod_regret_sharp {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    (hX : GConvexSet X) {D : ℝ} (hD0 : 0 < D) (hD : ∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D)
    {ℓ h : ℕ → M → ℝ} {g gh : ℕ → ∀ x, T x} {μ L η : ℝ} {G : ℕ → ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (hℓ : ∀ t, StronglyGConvexOn X (ℓ t) (g t) μ)
    (hh : ∀ t, GConvexOn X (h t) (gh t)) (hlip : ∀ t, GLipschitzGradOn X (gh t) L)
    {x q p a : ℕ → M}
    (hrun : IsRIODRun X ℓ h η (fun t => riodPrecision η L κmin D (G t) t) x q p a)
    (hG : ∀ t, ‖gh t (a t)‖ ≤ G t) {u : ℕ → M} (hu : ∀ t, u t ∈ X) (N : ℕ) :
    ∑ t ∈ range N, (ℓ t (a t) - ℓ t (u t)) +
        5 * μ / 12 * ∑ t ∈ range N, dist (x (t + 1)) (u t) ^ 2 ≤
      (2 * D * ∑ t ∈ range (N - 1), dist (u t) (u (t + 1)) + 3 * D ^ 2) / (2 * η) +
        η * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2 := by
  have hx : ∀ t, x t ∈ X := by
    intro t
    cases t with
    | zero => exact hrun.1
    | succ t => exact (hrun.2 t).2.2.2.1
  have hc0 : 0 < 1 / (2 * η) := by positivity
  have hstep : ∀ t, ℓ t (a t) - ℓ t (u t) + 5 * μ / 12 * dist (x (t + 1)) (u t) ^ 2 ≤
      η * ‖g t (a t) - gh t (a t)‖ ^ 2 +
        1 / (2 * η) * (dist (x t) (u t) ^ 2 - dist (x (t + 1)) (u t) ^ 2) +
          D ^ 2 / η * (((t : ℝ) + 2) ^ 2)⁻¹ := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hN : (1 : ℝ) ≤ ((t : ℝ) + 2) ^ 2 := by nlinarith
    have hΔ : 0 < (((t : ℝ) + 2) ^ 2)⁻¹ := by positivity
    have hΔ1 : (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
    have hβ : 5 / 6 ≤ (1 + (((t : ℝ) + 2) ^ 2)⁻¹) / (1 + 2 * (((t : ℝ) + 2) ^ 2)⁻¹) := by
      have hd : (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 / 4 := by
        rw [← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1 := riod_step_norm_weighted hU hL hH hκmin hκ hX hη hμ hβ (hℓ t) (hh t) (hlip t)
      (hrun.2 t) (riodPrecision_nonneg hη t) (two_mul_riodPrecision_lt hη L κmin D (G t) t) hΔ
      hΔ1
      (div_pos (pow_pos hD0 2) hη) (hu t)
      (riodConstant_add_le hη hκmin hD0 (norm_nonneg _) (hG t) t)
    have h2 : dist (x (t + 1)) (u t) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hD _ (hx (t + 1)) _ (hu t)) 2
    have h3 : 1 / (2 * η) * ((((t : ℝ) + 2) ^ 2)⁻¹ * dist (x (t + 1)) (u t) ^ 2) ≤
        1 / (2 * η) * ((((t : ℝ) + 2) ^ 2)⁻¹ * D ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hΔ.le) hc0.le
    have h4 : 1 / (2 * η) * (dist (x t) (u t) ^ 2 +
        ((((t : ℝ) + 2) ^ 2)⁻¹ - 1 - μ * η * (5 / 6)) * dist (x (t + 1)) (u t) ^ 2) =
        1 / (2 * η) * (dist (x t) (u t) ^ 2 - dist (x (t + 1)) (u t) ^ 2) +
          1 / (2 * η) * ((((t : ℝ) + 2) ^ 2)⁻¹ * dist (x (t + 1)) (u t) ^ 2) -
            5 * μ / 12 * dist (x (t + 1)) (u t) ^ 2 := by
      field_simp
      ring
    have h5 : 1 / (2 * η) * ((((t : ℝ) + 2) ^ 2)⁻¹ * D ^ 2) +
        D ^ 2 / η * (((t : ℝ) + 2) ^ 2)⁻¹ / 2 = D ^ 2 / η * (((t : ℝ) + 2) ^ 2)⁻¹ := by
      field_simp
      ring
    rw [h4] at h1
    linarith
  have hsumΔ : D ^ 2 / η * ∑ t ∈ range N, (((t : ℝ) + 2) ^ 2)⁻¹ ≤ D ^ 2 / η :=
    mul_le_of_le_one_right (by positivity) (sum_inv_add_two_sq_le_one N)
  have h0 : dist (x 0) (u 0) ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hD _ (hx 0) _ (hu 0)) 2
  cases N with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, add_zero, zero_tsub]
    positivity
  | succ N =>
    have h1 := sum_le_sum fun t (_ : t ∈ range (N + 1)) => hstep t
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      ← mul_sum] at h1
    have h2 := sum_sq_dist_sub_le hD hx hu N
    have h3 : 0 ≤ dist (x (N + 1)) (u N) ^ 2 := sq_nonneg _
    have h4 : 1 / (2 * η) * ∑ t ∈ range (N + 1),
        (dist (x t) (u t) ^ 2 - dist (x (t + 1)) (u t) ^ 2) ≤
        1 / (2 * η) * (D ^ 2 + 2 * D * ∑ t ∈ range N, dist (u t) (u (t + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0.le
    rw [Nat.add_sub_cancel]
    have h5 : (2 * D * ∑ t ∈ range N, dist (u t) (u (t + 1)) + 3 * D ^ 2) / (2 * η) =
        1 / (2 * η) * (D ^ 2 + 2 * D * ∑ t ∈ range N, dist (u t) (u (t + 1))) + D ^ 2 / η := by
      field_simp
      ring
    rw [h5]
    linarith

/-- Original specialization, retaining the earlier proof interface. -/
theorem riod_regret_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    (hX : GConvexSet X) {D : ℝ} (hD0 : 0 < D) (hD : ∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D)
    {ℓ h : ℕ → M → ℝ} {g gh : ℕ → ∀ x, T x} {μ L η : ℝ} {G : ℕ → ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (_hμη : μ * η ≤ 1) (hℓ : ∀ t, StronglyGConvexOn X (ℓ t) (g t) μ)
    (hh : ∀ t, GConvexOn X (h t) (gh t)) (hlip : ∀ t, GLipschitzGradOn X (gh t) L)
    {x q p a : ℕ → M}
    (hrun : IsRIODRun X ℓ h η (fun t => riodPrecision η L κmin D (G t) t) x q p a)
    (hG : ∀ t, ‖gh t (a t)‖ ≤ G t) {u : ℕ → M} (hu : ∀ t, u t ∈ X) (N : ℕ) :
    ∑ t ∈ range N, (ℓ t (a t) - ℓ t (u t)) +
        μ / 4 * ∑ t ∈ range N, dist (x (t + 1)) (u t) ^ 2 ≤
      (2 * D * ∑ t ∈ range (N - 1), dist (u t) (u (t + 1)) + 3 * D ^ 2) / (2 * η) +
        η * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2 := by
  refine le_trans ?_ (riod_regret_sharp hU hL hH hκmin hκ hX hD0 hD hη hμ hℓ hh hlip hrun hG hu N)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _

end Lemmata.RiemannianOptimism
