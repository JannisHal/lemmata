module

public import Lemmata.Riemannian.Main

@[expose] public section

/-!
# Gradient methods for the subproblems

The methods of the appendices for strongly convex smooth problems on a geodesically convex set:
the projection onto a ball, metric-projected gradient descent, gradient descent with an
upper bound on the distances, the method that minimizes the smoothness model over the set, and
the warm start.
-/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Proposition 14, the projection onto a ball.** For `0 ≤ r < d(x, y)`, the point of the
geodesic from `x` to `y` at distance `r` from `x` is a metric projection of `y` onto the closed
ball of radius `r` around `x`. -/
theorem ball_projection {x y : M} {r : ℝ} (hr : 0 ≤ r) (hry : r < dist x y) :
    IsProjection (Metric.closedBall x r) y (geodesic x y (r / dist x y)) := by
  have hd : 0 < dist x y := hr.trans_lt hry
  have ht : r / dist x y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr hd.le, (div_le_one hd).mpr hry.le⟩
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Metric.mem_closedBall, dist_comm, dist_left_geodesic x y ht, div_mul_cancel₀ _ hd.ne']
  · rw [dist_geodesic_right x y ht]
    have h1 : (1 - r / dist x y) * dist x y = dist x y - r := by field_simp
    rw [h1]
    have h2 := dist_triangle x z y
    have h3 : dist x z ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz
    linarith

/-- **Proposition 15, one step, with the corrected rate.** Let the upper cosine inequality hold
for `κmin` and the lower one for some `κmax ≤ 0`, and let `ζ = ζ_D < 2` and
`η = (2 - ζ) / L`. If `x ∈ X` and `x* ∈ X` with `d(x, x*) ≤ D`, `x̃ = exp_x(-η ∇f(x))` satisfies
`f(x*) ≤ f(x̃) ≤ f(x) + ⟪∇f(x), log_x x̃⟫ + (L/2) d(x, x̃)²`, `f` is `μ`-strongly convex from `x`
towards `x*`, and `x'` is a metric projection of `x̃` onto the geodesically convex set `X`, then
`d(x', x*)² ≤ (1 - μ (2 - ζ) / L) d(x, x*)²`. -/
theorem proj_rgd_step {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {g : ∀ x, T x}
    {L μ D : ℝ} (hL0 : 0 < L) (hζ : zeta κmin D < 2) {x xt x' xs : M} (hxs : xs ∈ X)
    (hD : dist x xs ≤ D) (hstep : logMap x xt = -(((2 - zeta κmin D) / L) • g x))
    (hmin : f xs ≤ f xt)
    (hsm : f xt ≤ f x + ⟪g x, logMap x xt⟫ + L / 2 * dist x xt ^ 2)
    (hsc : f x + ⟪g x, logMap x xs⟫ + μ / 2 * dist x xs ^ 2 ≤ f xs)
    (hp : IsProjection X xt x') :
    dist x' xs ^ 2 ≤ (1 - μ * (2 - zeta κmin D) / L) * dist x xs ^ 2 := by
  set ζ := zeta κmin D with hζdef
  set η := (2 - ζ) / L with hη
  have hζ1 : 1 ≤ ζ := one_le_zeta κmin (dist_nonneg.trans hD)
  have hη0 : 0 < η := div_pos (by linarith) hL0
  set G := ‖g x‖ ^ 2
  have hdx : dist x xt ^ 2 = η ^ 2 * G := by
    rw [← norm_logMap, hstep, norm_neg, norm_smul, Real.norm_of_nonneg hη0.le, mul_pow]
  have hin : ⟪g x, logMap x xt⟫ = -(η * G) := by
    rw [hstep, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  -- the cosine inequality at `x`
  have hcos := hU.le_of_le x xt xs hD
  have hin2 : ⟪logMap x xt, logMap x xs⟫ = -(η * ⟪g x, logMap x xs⟫) := by
    rw [hstep, inner_neg_left, real_inner_smul_left]
  -- the gradient bound from optimality, strong convexity and smoothness
  have hgrad : η * ζ / 2 * G ≤ -⟪g x, logMap x xs⟫ - μ / 2 * dist x xs ^ 2 := by
    have e : η - L * η ^ 2 / 2 = η * ζ / 2 := by rw [hη]; field_simp; ring
    have e2 : η * G - L / 2 * (η ^ 2 * G) = η * ζ / 2 * G := by rw [← e]; ring
    rw [hin, hdx] at hsm
    linarith
  have hxt : dist xt xs ^ 2 ≤ (1 - μ * η) * dist x xs ^ 2 := by
    have h1 : dist xt xs ^ 2 ≤ ζ * (η ^ 2 * G) + dist x xs ^ 2 + 2 * η * ⟪g x, logMap x xs⟫ := by
      rw [← hdx]; linarith
    have h2 : ζ * (η ^ 2 * G) ≤ 2 * η * (-⟪g x, logMap x xs⟫ - μ / 2 * dist x xs ^ 2) := by
      have := mul_le_mul_of_nonneg_left hgrad (by positivity : (0 : ℝ) ≤ 2 * η)
      nlinarith
    nlinarith
  have hpr : dist x' xs ≤ dist xt xs := dist_le_of_isProjection hU hL hκ hX hp hxs
  have hpr2 : dist x' xs ^ 2 ≤ dist xt xs ^ 2 := pow_le_pow_left₀ dist_nonneg hpr 2
  have e : μ * η = μ * (2 - ζ) / L := by rw [hη]; ring
  rw [← e]
  linarith

/-- **The rate printed in Proposition 15 is wrong.** On the real line, `f(x) = x² / 2` with the
gradient `x` is `1`-smooth and `1`-strongly convex, `ζ_2 = 1` for curvature `0`, and the ball
of radius `1` around the initial point `1` contains the minimizer `0`. The step with
`η = (2 - ζ_2)/1 = 1` goes from `1` to `0`, which is its own projection. The printed bound
`d(x₁, x*)² ≤ (1 - 2 μ (2 - ζ) / L) d(x₀, x*)²` would give `0 ≤ -1`. -/
theorem printed_proj_rgd_fails :
    GSmoothOn Set.univ (fun x : ℝ => x ^ 2 / 2) (fun x => x) 1 ∧
    StronglyGConvexOn Set.univ (fun x : ℝ => x ^ 2 / 2) (fun x => x) 1 ∧
    zeta 0 2 = 1 ∧ (0 : ℝ) ∈ Metric.closedBall (1 : ℝ) (2 / 2) ∧
    logMap (1 : ℝ) 0 = -(((2 - zeta 0 2) / 1) • (1 : ℝ)) ∧
    IsProjection (Metric.closedBall (1 : ℝ) (2 / 2)) 0 0 ∧
    ¬ (dist (0 : ℝ) 0 ^ 2 ≤ (1 - 2 * 1 * (2 - zeta 0 2) / 1) * dist (1 : ℝ) 0 ^ 2) := by
  have hz : zeta 0 2 = 1 := zeta_of_nonneg le_rfl 2
  refine ⟨fun x _ y _ => ?_, fun x _ y _ => ?_, hz, ?_, ?_, ⟨?_, fun y _ => ?_⟩, ?_⟩
  · change y ^ 2 / 2 ≤ x ^ 2 / 2 + ⟪x, logMap x y⟫ + 1 / 2 * dist x y ^ 2
    rw [euclidean_logMap, Real.dist_eq, sq_abs]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith
  · change x ^ 2 / 2 + ⟪x, logMap x y⟫ + 1 / 2 * dist x y ^ 2 ≤ y ^ 2 / 2
    rw [euclidean_logMap, Real.dist_eq, sq_abs]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith
  · rw [Metric.mem_closedBall, Real.dist_eq]; norm_num
  · rw [euclidean_logMap, hz]; norm_num
  · rw [Metric.mem_closedBall, Real.dist_eq]; norm_num
  · rw [dist_self]; exact dist_nonneg
  · rw [hz, dist_self, Real.dist_eq]; norm_num

/-- **Theorem 16, gradient descent with step `1 / L`.** If the steps satisfy the smoothness
inequality, `f` is convex from each iterate towards `x*`, `x*` is not worse than the iterates
and `d(x_t, x*) ≤ R` for `t < T`, then `f(x_T) - f(x*) ≤ 2 L R² / T`. -/
theorem rgd_sublinear {f : M → ℝ} {g : ∀ x, T x} {L R : ℝ} {xs : M} {x : ℕ → M}
    (hL : 0 < L) (hR : 0 ≤ R) {N : ℕ} (hN : 0 < N)
    (hstep : ∀ t < N, logMap (x t) (x (t + 1)) = -((1 / L) • g (x t)))
    (hsm : ∀ t < N, f (x (t + 1)) ≤
      f (x t) + ⟪g (x t), logMap (x t) (x (t + 1))⟫ + L / 2 * dist (x t) (x (t + 1)) ^ 2)
    (hcvx : ∀ t < N, f (x t) + ⟪g (x t), logMap (x t) xs⟫ ≤ f xs)
    (hmin : ∀ t ≤ N, f xs ≤ f (x t)) (hdist : ∀ t < N, dist (x t) xs ≤ R) :
    f (x N) - f xs ≤ 2 * L * R ^ 2 / N := by
  set Δ : ℕ → ℝ := fun t => f (x t) - f xs with hΔ
  have hΔ0 : ∀ t ≤ N, 0 ≤ Δ t := fun t ht => sub_nonneg.mpr (hmin t ht)
  -- descent and the gradient lower bound
  have hdesc : ∀ t < N, Δ (t + 1) ≤ Δ t - ‖g (x t)‖ ^ 2 / (2 * L) := by
    intro t ht
    have h := hsm t ht
    rw [hstep t ht, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← norm_logMap, hstep t ht, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h
    simp only [hΔ]
    have e : 1 / L * ‖g (x t)‖ ^ 2 - L / 2 * (1 / L * ‖g (x t)‖) ^ 2 =
        ‖g (x t)‖ ^ 2 / (2 * L) := by field_simp; ring
    linarith
  have hgap : ∀ t < N, Δ t ≤ R * ‖g (x t)‖ := by
    intro t ht
    have h1 := hcvx t ht
    have h2 := real_inner_le_norm (g (x t)) (-logMap (x t) xs)
    rw [inner_neg_right, norm_neg, norm_logMap] at h2
    simp only [hΔ]
    nlinarith [mul_le_mul_of_nonneg_left (hdist t ht) (norm_nonneg (g (x t)))]
  have hsq : ∀ t < N, Δ t ^ 2 ≤ 2 * L * R ^ 2 * (Δ t - Δ (t + 1)) := by
    intro t ht
    have h1 := hgap t ht
    have h2 := hdesc t ht
    have h3 : Δ t ^ 2 ≤ R ^ 2 * ‖g (x t)‖ ^ 2 := by
      have := pow_le_pow_left₀ (hΔ0 t ht.le) h1 2
      rwa [mul_pow] at this
    have h4 : ‖g (x t)‖ ^ 2 ≤ 2 * L * (Δ t - Δ (t + 1)) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * L)
      field_simp at this ⊢
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg R)]
  have hmono' : ∀ k t, t + k ≤ N → Δ (t + k) ≤ Δ t := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      have h1 := hdesc (t + k) (by omega)
      have h2 := ih t (by omega)
      have h3 : ‖g (x (t + k))‖ ^ 2 / (2 * L) ≥ 0 := by positivity
      rw [show t + (k + 1) = t + k + 1 by ring]
      linarith
  have hmono : ∀ t ≤ N, Δ N ≤ Δ t := by
    intro t ht
    have := hmono' (N - t) t (by omega)
    rwa [show t + (N - t) = N by omega] at this
  show Δ N ≤ 2 * L * R ^ 2 / N
  rcases (hΔ0 N le_rfl).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have hpos' : ∀ t ≤ N, 0 < Δ t := fun t ht => hpos.trans_le (hmono t ht)
  set c := 2 * L * R ^ 2 with hc
  have hc0 : 0 < c := by
    rcases hR.eq_or_lt with hR0 | hR0
    · exfalso
      have h := hgap 0 hN
      rw [← hR0, zero_mul] at h
      linarith [hpos' 0 (Nat.zero_le _)]
    · positivity
  -- the reciprocal grows by at least `1 / c` per step
  have hrec : ∀ t ≤ N, (t : ℝ) / c ≤ 1 / Δ t := by
    intro t ht
    induction t with
    | zero => simp only [Nat.cast_zero, zero_div]; exact le_of_lt (one_div_pos.mpr (hpos' 0 ht))
    | succ t ih =>
      have ht' : t < N := by omega
      have h1 := ih ht'.le
      have h2 := hsq t ht'
      have hp0 := hpos' t ht'.le
      have hp1 := hpos' (t + 1) ht
      have h3 : 1 / c ≤ 1 / Δ (t + 1) - 1 / Δ t := by
        rw [div_sub_div _ _ hp1.ne' hp0.ne', one_mul, mul_one, le_div_iff₀ (by positivity)]
        have h4 : Δ t * Δ (t + 1) ≤ Δ t ^ 2 := by
          have := hmono t ht'.le
          nlinarith [hdesc t ht', norm_nonneg (g (x t))]
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc0]
        nlinarith
      push_cast
      have e : ((t : ℝ) + 1) / c = t / c + 1 / c := by ring
      linarith
  have h := hrec N le_rfl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ hc0 (hpos' N le_rfl), one_mul] at h
  rw [le_div_iff₀ hN0]
  linarith

/-- **Proposition 17, with the rate `1 - μ / L`.** Let `X` be geodesically convex and let `f` be
`L`-smooth and `μ`-strongly convex on `X`, `0 ≤ μ ≤ L`. If `x' ∈ X` minimizes the smoothness
model `⟪∇f(x), log_x y⟫ + (L/2) d(x, y)²` over `y ∈ X`, then for every `x* ∈ X`,
`f(x') - f(x*) ≤ (1 - μ / L) (f(x) - f(x*))`. -/
theorem model_step {X : Set M} {f : M → ℝ} {g : ∀ x, T x} {L μ : ℝ} (hX : GConvexSet X)
    (hL : 0 < L) (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hsm : GSmoothOn X f g L)
    (hsc : StronglyGConvexOn X f g μ) {x x' xs : M} (hx : x ∈ X) (hxs : xs ∈ X)
    (hstep : x' ∈ X ∧ ∀ y ∈ X, ⟪g x, logMap x x'⟫ + L / 2 * dist x x' ^ 2 ≤
      ⟪g x, logMap x y⟫ + L / 2 * dist x y ^ 2) :
    f x' - f xs ≤ (1 - μ / L) * (f x - f xs) := by
  have hα : μ / L ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hμ hL.le, (div_le_one hL).mpr hμL⟩
  have h1 := hsm x hx x' hstep.1
  have h2 := hstep.2 _ (hX x hx xs hxs _ hα)
  rw [logMap_geodesic x xs hα, real_inner_smul_right, dist_left_geodesic x xs hα] at h2
  have h3 := hsc x hx xs hxs
  have e : L / 2 * (μ / L * dist x xs) ^ 2 = μ / L * (μ / 2 * dist x xs ^ 2) := by
    field_simp
  have h4 : μ / L * ⟪g x, logMap x xs⟫ ≤ μ / L * (f xs - f x - μ / 2 * dist x xs ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hα.1
  nlinarith

/-- **Remark 19, star convexity and star smoothness at `x'` suffice.** The warm start uses
only the two first-order bounds at the projection `x'`: for every `p ∈ X`,
`h(x') + ⟪∇h(x'), log_{x'} p⟫ ≤ h(p) ≤ h(x') + ⟪∇h(x'), log_{x'} p⟫ + (L'/2) d(x', p)²`. Then for
every `p ∈ X`, with `D' = d(x', x⁺)`, `h(p₀) - h(p) ≤ (ζ_{D'} L' / 2) d(x', p)²` and
`d(x', p) ≤ d(x, p)`. -/
theorem warm_start_star {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ x, T x} {L' : ℝ}
    (hL' : 0 < L') {x x' xp p₀ : M}
    (hsm : ∀ p ∈ X, h p ≤ h x' + ⟪gh x', logMap x' p⟫ + L' / 2 * dist x' p ^ 2)
    (hcvx : ∀ p ∈ X, h x' + ⟪gh x', logMap x' p⟫ ≤ h p)
    (hx' : IsProjection X x x') (hstep : logMap x' xp = -((1 / L') • gh x'))
    (hp₀ : IsProjection X xp p₀) {p : M} (hp : p ∈ X) :
    h p₀ - h p ≤ zeta κmin (dist x' xp) * L' / 2 * dist x' p ^ 2 ∧ dist x' p ≤ dist x p := by
  refine ⟨?_, dist_le_of_isProjection hU hL hκ hX hx' hp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = logMap x' xp := ⟨_, rfl⟩
  have hg : gh x' = -(L' • u) := by
    rw [hu, hstep, smul_neg, neg_neg, smul_smul, mul_one_div_cancel hL'.ne', one_smul]
  set ζ := zeta κmin (dist x' xp) with hζ
  -- smoothness at `p₀`, written as a square
  have h1 := hsm p₀ hp₀.1
  have hsq : ⟪gh x', logMap x' p₀⟫ + L' / 2 * dist x' p₀ ^ 2 =
      L' / 2 * (‖logMap x' p₀ - u‖ ^ 2 - ‖u‖ ^ 2) := by
    rw [hg, inner_neg_left, real_inner_smul_left, norm_sub_sq_real, ← norm_logMap x' p₀,
      real_inner_comm]
    ring
  -- the logarithm does not increase distances, and the projection is closest
  have h2 : ‖logMap x' p₀ - u‖ ≤ dist p₀ xp := by
    rw [hu]; exact hL.norm_logMap_sub_le hκ x' p₀ xp
  have h3 : dist p₀ xp ≤ dist p xp := hp₀.2 p hp
  have h4 : ‖logMap x' p₀ - u‖ ^ 2 ≤ dist p xp ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h2.trans h3) 2
  -- the upper cosine inequality at `x'`
  have h5 := hU.le_of_le x' p xp (le_refl (dist x' xp))
  rw [← hζ, ← hu] at h5
  have hun : ‖u‖ ^ 2 = dist x' xp ^ 2 := by rw [hu, norm_logMap]
  -- convexity at `p`
  have h6 := hcvx p hp
  have h7 : ⟪gh x', logMap x' p⟫ = -(L' * ⟪logMap x' p, u⟫) := by
    rw [hg, inner_neg_left, real_inner_smul_left, real_inner_comm]
  have h8 : L' / 2 * dist p xp ^ 2 ≤
      L' / 2 * (ζ * dist x' p ^ 2 + dist x' xp ^ 2 - 2 * ⟪logMap x' p, u⟫) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ L' / 2)
  have e1 : L' / 2 * (ζ * dist x' p ^ 2 + dist x' xp ^ 2 - 2 * ⟪logMap x' p, u⟫) =
      ζ * L' / 2 * dist x' p ^ 2 + L' / 2 * dist x' xp ^ 2 - L' * ⟪logMap x' p, u⟫ := by ring
  have e2 : L' / 2 * (‖logMap x' p₀ - u‖ ^ 2 - ‖u‖ ^ 2) =
      L' / 2 * ‖logMap x' p₀ - u‖ ^ 2 - L' / 2 * dist x' xp ^ 2 := by rw [hun]; ring
  linarith


/-- **Lemma 18, the warm start.** Let the upper cosine inequality hold for `κmin` and the lower
one for some `κmax ≤ 0`, let `X` be geodesically convex and `h` convex and `L'`-smooth on `X`.
Let `x'` be a projection of `x` onto `X`, `x⁺ = exp_{x'}(-∇h(x') / L')` and `p₀` a projection of
`x⁺` onto `X`. For every `p ∈ X`, with `D' = d(x', x⁺)`,
`h(p₀) - h(p) ≤ (ζ_{D'} L' / 2) d(x', p)²` and `d(x', p) ≤ d(x, p)`. -/
theorem warm_start {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ x, T x} {L' : ℝ}
    (hL' : 0 < L') (hsm : GSmoothOn X h gh L') (hcvx : GConvexOn X h gh) {x x' xp p₀ : M}
    (hx' : IsProjection X x x') (hstep : logMap x' xp = -((1 / L') • gh x'))
    (hp₀ : IsProjection X xp p₀) {p : M} (hp : p ∈ X) :
    h p₀ - h p ≤ zeta κmin (dist x' xp) * L' / 2 * dist x' p ^ 2 ∧ dist x' p ≤ dist x p :=
  warm_start_star hU hL hκ hX hL' (fun q hq => hsm x' hx'.1 q hq) (fun q hq => hcvx x' hx'.1 q hq)
    hx' hstep hp₀ hp

/-- **The printed form of Remark 19 fails.** The remark bounds `h(p)` above by
`h(x') + ⟪∇h(x'), log_{x'} p⟫ + (L'/2) d(x, p)²`, with the projected point `x` in place of its
projection `x'`. On `X = [0, 1] ⊆ ℝ` take `x = 2`, whose projection is `x' = 1`, the convex
quadratic `h(p) = (p - 1) + (3/2)(p - 1)²` with gradient `1 + 3(p - 1)`, and `L' = 1`. Both printed
bounds hold at `x'`. The step goes from `x'` to `x⁺ = 0`, which is its own projection `p₀`, and
at `p = x'` the conclusion `h(p₀) - h(p) ≤ C d(x', p)² = 0` fails for every `C`, since
`h(0) - h(1) = 1/2`. -/
theorem star_warm_start_printed_fails :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ((1 : ℝ) - 1 + 3 / 2 * (1 - 1) ^ 2) +
      ⟪(1 : ℝ) + 3 * (1 - 1), logMap (1 : ℝ) p⟫ ≤ (p - 1) + 3 / 2 * (p - 1) ^ 2) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, (p - 1) + 3 / 2 * (p - 1) ^ 2 ≤
      ((1 : ℝ) - 1 + 3 / 2 * (1 - 1) ^ 2) + ⟪(1 : ℝ) + 3 * (1 - 1), logMap (1 : ℝ) p⟫ +
        1 / 2 * dist (2 : ℝ) p ^ 2) ∧
    IsProjection (Set.Icc (0 : ℝ) 1) 2 1 ∧
    logMap (1 : ℝ) 0 = -((1 / 1 : ℝ) • ((1 : ℝ) + 3 * (1 - 1))) ∧
    IsProjection (Set.Icc (0 : ℝ) 1) 0 0 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ C : ℝ, C * dist (1 : ℝ) 1 ^ 2 < ((0 : ℝ) - 1 + 3 / 2 * (0 - 1) ^ 2) -
      ((1 : ℝ) - 1 + 3 / 2 * (1 - 1) ^ 2) := by
  refine ⟨fun p _ => ?_, fun p hp => ?_, ⟨⟨by norm_num, le_rfl⟩, fun y hy => ?_⟩, ?_,
    ⟨⟨le_rfl, by norm_num⟩, fun y _ => ?_⟩, ⟨by norm_num, le_rfl⟩, fun C => ?_⟩
  · rw [euclidean_logMap]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (p - 1)]
  · rw [euclidean_logMap, Real.dist_eq, sq_abs]
    simp only [RCLike.inner_apply, conj_trivial]
    obtain ⟨h0, h1⟩ := hp
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  · rw [Real.dist_eq, Real.dist_eq]
    obtain ⟨_, h1⟩ := hy
    rw [abs_of_nonpos (by norm_num : (1 : ℝ) - 2 ≤ 0), abs_of_nonpos (by linarith : y - 2 ≤ 0)]
    linarith
  · rw [euclidean_logMap]; norm_num
  · rw [dist_self]; exact dist_nonneg
  · rw [dist_self]; norm_num

/-- **The subroutine of Remark 20.** Start with the warm start `p₀` and iterate the model step
of Proposition 17. If `h` is convex, `L'`-smooth and `μ'`-strongly convex on `X` with
`0 ≤ μ' ≤ L'`, and `y*` minimizes `h` on `X`, then after `n` model steps
`h(pₙ) - h(y*) ≤ (1 - μ'/L')ⁿ (ζ_{D'} L' / 2) d(x, y*)²`, with `D' = d(x', x⁺)` as in the warm
start. Each step uses one gradient of `h` and one minimization of the model over `X`. -/
theorem subroutine_rate {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ x, T x} {L' μ' : ℝ}
    (hL' : 0 < L') (hμ' : 0 ≤ μ') (hμL : μ' ≤ L') (hsm : GSmoothOn X h gh L')
    (hsc : StronglyGConvexOn X h gh μ') {x x' xp ys : M} (hx' : IsProjection X x x')
    (hstep : logMap x' xp = -((1 / L') • gh x')) (hys : ys ∈ X) {pk : ℕ → M}
    (hp₀ : IsProjection X xp (pk 0))
    (hrun : ∀ k, pk (k + 1) ∈ X ∧ ∀ y ∈ X, ⟪gh (pk k), logMap (pk k) (pk (k + 1))⟫ +
      L' / 2 * dist (pk k) (pk (k + 1)) ^ 2 ≤ ⟪gh (pk k), logMap (pk k) y⟫ +
        L' / 2 * dist (pk k) y ^ 2) (n : ℕ) :
    h (pk n) - h ys ≤ (1 - μ' / L') ^ n * (zeta κmin (dist x' xp) * L' / 2 * dist x ys ^ 2) := by
  have hcvx : GConvexOn X h gh := by
    intro a ha b hb
    have := hsc a ha b hb
    nlinarith [sq_nonneg (dist a b)]
  have hws := warm_start hU hL hκ hX hL' hsm hcvx hx' hstep hp₀ hys
  have hz : 0 ≤ zeta κmin (dist x' xp) := (zeta_pos κmin dist_nonneg).le
  have hstart : h (pk 0) - h ys ≤ zeta κmin (dist x' xp) * L' / 2 * dist x ys ^ 2 := by
    have := pow_le_pow_left₀ dist_nonneg hws.2 2
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity :
      (0 : ℝ) ≤ zeta κmin (dist x' xp) * L' / 2)]
  have hq : 0 ≤ 1 - μ' / L' := sub_nonneg.mpr ((div_le_one hL').mpr hμL)
  have hmem : ∀ k, pk k ∈ X := fun k => by
    cases k with
    | zero => exact hp₀.1
    | succ k => exact (hrun k).1
  induction n with
  | zero => simpa using hstart
  | succ n ih =>
    have h1 := model_step hX hL' hμ' hμL hsm hsc (hmem n) hys (hrun n)
    calc h (pk (n + 1)) - h ys ≤ (1 - μ' / L') * (h (pk n) - h ys) := h1
      _ ≤ (1 - μ' / L') * ((1 - μ' / L') ^ n *
          (zeta κmin (dist x' xp) * L' / 2 * dist x ys ^ 2)) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = (1 - μ' / L') ^ (n + 1) * (zeta κmin (dist x' xp) * L' / 2 * dist x ys ^ 2) := by
          ring

/-- A computable stopping rule for a linear rate: if `0 < q ≤ 1`, `0 ≤ a`, `0 < c` and
`log(a / c) / q ≤ n`, then `(1 - q)ⁿ a ≤ c`. -/
theorem linear_stop {q a c : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 ≤ a) (hc : 0 < c) {n : ℕ}
    (hn : Real.log (a / c) / q ≤ n) : (1 - q) ^ n * a ≤ c := by
  have h0 : 0 ≤ 1 - q := by linarith
  rcases le_or_gt a c with hac | hac
  · calc (1 - q) ^ n * a ≤ 1 * a :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ h0 (by linarith)) ha
      _ ≤ c := by linarith
  · have ha0 : 0 < a := hc.trans hac
    have h1 : (1 - q) ^ n ≤ Real.exp (-(q * n)) := by
      calc (1 - q) ^ n ≤ Real.exp (-q) ^ n := by
            apply pow_le_pow_left₀ h0
            have := Real.add_one_le_exp (-q)
            linarith
        _ = Real.exp (-(q * n)) := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.log (a / c) ≤ q * n := by
      rwa [div_le_iff₀ hq, mul_comm] at hn
    have h3 : Real.exp (-(q * n)) ≤ c / a := by
      calc Real.exp (-(q * n)) ≤ Real.exp (-Real.log (a / c)) := Real.exp_le_exp.mpr (by linarith)
        _ = c / a := by
          rw [Real.exp_neg, Real.exp_log (div_pos ha0 hc), inv_div]
    calc (1 - q) ^ n * a ≤ c / a * a := mul_le_mul_of_nonneg_right (h1.trans h3) ha
      _ = c := div_mul_cancel₀ c ha0.ne'

/-- **Remark 20 and Algorithm 3 for the proximal subproblem.** Let the upper cosine inequality
hold for `κmin` and the lower one for some `κmax ≤ 0`, let `X` be geodesically convex and
contained in the ball of radius `2D` around `x_k`, and let `f` be convex and `L`-smooth on `X`.
With `λ = ζ_{2D} / L`, the subproblem `h(y) = f(y) + d(y, x_k)² / (2λ)` is `2L`-smooth and
`(L / ζ_{2D})`-strongly convex on `X`. Run the warm start and the model steps of Algorithm 3
with `L' = 2L`. For every `c > 0` and `y* ∈ X`, after
`n ≥ 2 ζ_{2D} log(ζ_{D'} L / c)` steps, where `D' = d(x', x⁺)` is known after the warm start,
`h(pₙ) - h(y*) ≤ c d(x_k, y*)²`. -/
theorem prox_subroutine {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {gf : ∀ x, T x} {L D c : ℝ}
    (hL0 : 0 < L) (hc : 0 < c) (hsm : GSmoothOn X f gf L) (hcvx : StronglyGConvexOn X f gf 0)
    {xk x' xp ys : M} (hXD : X ⊆ Metric.closedBall xk (2 * D)) (hx' : IsProjection X xk x')
    (hstep : logMap x' xp = -((1 / (2 * L)) •
      (gf x' + (L / zeta κmin (2 * D)) • -logMap x' xk)))
    (hys : ys ∈ X) {pk : ℕ → M} (hp₀ : IsProjection X xp (pk 0))
    (hrun : ∀ k, pk (k + 1) ∈ X ∧ ∀ y ∈ X,
      ⟪gf (pk k) + (L / zeta κmin (2 * D)) • -logMap (pk k) xk, logMap (pk k) (pk (k + 1))⟫ +
          2 * L / 2 * dist (pk k) (pk (k + 1)) ^ 2 ≤
        ⟪gf (pk k) + (L / zeta κmin (2 * D)) • -logMap (pk k) xk, logMap (pk k) y⟫ +
          2 * L / 2 * dist (pk k) y ^ 2)
    {n : ℕ} (hn : 2 * zeta κmin (2 * D) * Real.log (zeta κmin (dist x' xp) * L / c) ≤ n) :
    (f (pk n) + L / zeta κmin (2 * D) * (dist (pk n) xk ^ 2 / 2)) -
        (f ys + L / zeta κmin (2 * D) * (dist ys xk ^ 2 / 2)) ≤ c * dist xk ys ^ 2 := by
  set ζ := zeta κmin (2 * D) with hζ
  have hD2 : 0 ≤ 2 * D := dist_nonneg.trans (Metric.mem_closedBall.mp (hXD hys))
  have hζ1 : 1 ≤ ζ := one_le_zeta κmin hD2
  have hζ0 : 0 < ζ := zero_lt_one.trans_le hζ1
  have hw : 0 ≤ L / ζ := by positivity
  -- the constants of the subproblem
  have hs2 : GSmoothOn X (fun y => f y + L / ζ * (dist y xk ^ 2 / 2))
      (fun y => gf y + (L / ζ) • -logMap y xk) (2 * L) := by
    have := hsm.add (((hU.gSmoothOn_sqDist xk (2 * D)).mono hXD).smul hw)
    have e : L + L / ζ * ζ = 2 * L := by field_simp; ring
    rwa [e] at this
  have hc2 : StronglyGConvexOn X (fun y => f y + L / ζ * (dist y xk ^ 2 / 2))
      (fun y => gf y + (L / ζ) • -logMap y xk) (L / ζ) := by
    have := hcvx.add ((hL.stronglyGConvexOn_sqDist_of_nonpos hκ xk X).smul hw)
    rwa [zero_add, mul_one] at this
  have hμL : L / ζ ≤ 2 * L := by
    rw [div_le_iff₀ hζ0]; nlinarith
  have hrate := subroutine_rate hU hL hκ hX (by positivity : (0 : ℝ) < 2 * L) hw hμL hs2 hc2 hx'
    hstep hys hp₀ hrun n
  have hq : L / ζ / (2 * L) = 1 / (2 * ζ) := by field_simp
  rw [hq] at hrate
  have hz' : 0 ≤ zeta κmin (dist x' xp) := (zeta_pos κmin dist_nonneg).le
  have hstop := linear_stop (q := 1 / (2 * ζ)) (a := zeta κmin (dist x' xp) * L)
    (by positivity) (by rw [div_le_one (by positivity)]; linarith) (by positivity) hc
    (n := n) (by rw [div_div_eq_mul_div, div_one]; linarith [hn])
  have e : zeta κmin (dist x' xp) * (2 * L) / 2 * dist xk ys ^ 2 =
      zeta κmin (dist x' xp) * L * dist xk ys ^ 2 := by ring
  rw [e] at hrate
  calc _ ≤ (1 - 1 / (2 * ζ)) ^ n * (zeta κmin (dist x' xp) * L * dist xk ys ^ 2) := hrate
    _ = (1 - 1 / (2 * ζ)) ^ n * (zeta κmin (dist x' xp) * L) * dist xk ys ^ 2 := by ring
    _ ≤ c * dist xk ys ^ 2 := mul_le_mul_of_nonneg_right hstop (sq_nonneg _)

end Lemmata.RiemannianAcceleration
