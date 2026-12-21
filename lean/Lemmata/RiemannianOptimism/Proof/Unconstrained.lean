module

public import Lemmata.RiemannianOptimism.Proof.Rioda

@[expose] public section

/-!
# The min-max method RIODA on unconstrained problems

On an unconstrained problem the partial gradients are not bounded in advance. Instead, the
exact proximal point `q` of the hint of a player is an interior point of the set, where the
gradient of the hint is `η⁻¹ • logMap q x`. So the gradient at the played point is bounded by
a multiple of `d(x, q)`, and the parameter `E` of the analysis is a multiple of `d(x, q)²`.
The distance `d(x, q)` is bounded through the distance from the saddle point: a proximal point
for `f(·, y)` is close to a minimizer of `f(·, ys)` when `y` is close to `ys`.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace
open Finset

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

/-! ### Proximal points and minimizers -/

/-- **A proximal point and a minimizer of a nearby function.** Let `q` be a proximal point of
`x` over `X` for a smooth function `h` with the gradient `gh`, and let `xs` minimize over `X` a
convex function `hs` with the gradient `gs`. If `‖gh q - gs q‖ ≤ δ`, then
`d(q, x)² + d(q, xs)² ≤ d(x, xs)² + 2 η δ d(q, xs)`. -/
theorem prox_near_minimizer_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h hs : M → ℝ}
    {gh gs : ∀ x, T x} {Lh η δ : ℝ} (hη : 0 < η) (hh : GSmoothOn X h gh Lh)
    (hc : GConvexOn X hs gs) {x q xs : M} (hxs : xs ∈ X) (hmin : ∀ z ∈ X, hs xs ≤ hs z)
    (hq : IsProximalPoint X h η x q) (hδ : ‖gh q - gs q‖ ≤ δ) :
    dist q x ^ 2 + dist q xs ^ 2 ≤ dist x xs ^ 2 + 2 * η * δ * dist q xs := by
  have h1 := inner_le_of_isProximalPoint hU hX hh hη hq hxs
  have h2 : ⟪gs q, logMap q xs⟫ ≤ 0 := by
    have h3 := hc q hq.1 xs hxs
    have h4 := hmin q hq.1
    linarith
  have h5 : ⟪gh q, logMap q xs⟫ ≤ δ * dist q xs := by
    have h6 : ⟪gh q, logMap q xs⟫ = ⟪gh q - gs q, logMap q xs⟫ + ⟪gs q, logMap q xs⟫ := by
      rw [inner_sub_left]
      ring
    have h7 := real_inner_le_norm (gh q - gs q) (logMap q xs)
    rw [norm_logMap] at h7
    have h8 : ‖gh q - gs q‖ * dist q xs ≤ δ * dist q xs :=
      mul_le_mul_of_nonneg_right hδ dist_nonneg
    linarith
  have h9 := hL.of_nonpos hκ q x xs
  have h10 : ⟪logMap q x, logMap q xs⟫ ≤ η * (δ * dist q xs) := by
    have h11 := mul_le_mul_of_nonneg_left (h1.trans h5) hη.le
    rwa [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at h11
  linarith

/-- From `d² + D² ≤ a² + 2 e D` it follows that `D ≤ a + 2 e` and `d² ≤ a² + e²`. -/
theorem sq_add_sq_le_real {D d a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : d ^ 2 + D ^ 2 ≤ a ^ 2 + 2 * e * D) : D ≤ a + 2 * e ∧ d ^ 2 ≤ a ^ 2 + e ^ 2 := by
  constructor
  · by_contra hcon
    rw [not_le] at hcon
    have hDa : 0 < D + a := by linarith
    nlinarith [sq_nonneg d, mul_pos (sub_pos.mpr hcon) hDa, mul_nonneg he ha]
  · nlinarith [sq_nonneg (D - e)]

/-- **The gradient at an interior proximal point.** If a closed ball of positive radius around
the proximal point `q` of `x` lies in `X`, then the gradient of the function at `q` is
`η⁻¹ • logMap q x`. -/
theorem prox_gradient_of_ball_subset [HasExpMap M T] {κ : ℝ} (hU : CosineUpper M κ)
    {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ x, T x} {Lh η : ℝ}
    (hh : GSmoothOn X h gh Lh) (hη : 0 < η) {x q : M} (hq : IsProximalPoint X h η x q) {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall q r ⊆ X) : gh q = η⁻¹ • logMap q x := by
  obtain ⟨w, hw⟩ : ∃ w, w = η⁻¹ • logMap q x - gh q := ⟨_, rfl⟩
  suffices h0 : w = 0 by
    rw [hw, sub_eq_zero] at h0
    exact h0.symm
  by_contra hne
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hne
  obtain ⟨s, hs⟩ : ∃ s, s = r / ‖w‖ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hd : dist (expMap q (s • w)) q = r := by
    rw [dist_comm, dist_expMap, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hs,
      div_mul_cancel₀ _ hnw.ne']
  have hy : expMap q (s • w) ∈ X := hball (Metric.mem_closedBall.mpr hd.le)
  have h1 := inner_le_of_isProximalPoint hU hX hh hη hq hy
  rw [logMap_expMap, real_inner_smul_right, real_inner_smul_right] at h1
  have e : ⟪w, w⟫ = η⁻¹ * ⟪logMap q x, w⟫ - ⟪gh q, w⟫ := by
    nth_rewrite 1 [hw]
    rw [inner_sub_left, real_inner_smul_left]
  rw [real_inner_self_eq_norm_sq] at e
  have h2 : s * ‖w‖ ^ 2 = η⁻¹ * (s * ⟪logMap q x, w⟫) - s * ⟪gh q, w⟫ := by
    rw [e]
    ring
  have h3 := mul_pos hs0 (pow_pos hnw 2)
  linarith

/-- A Lipschitz gradient at one point in terms of its norm at another. -/
theorem norm_grad_le_of_lipschitz {X : Set M} {gh : ∀ x, T x} {L : ℝ}
    (hlip : GLipschitzGradOn X gh L) {q a : M} (hq : q ∈ X) (ha : a ∈ X) :
    ‖gh a‖ ≤ L * dist a q + ‖gh q‖ := by
  have h1 := hlip a ha q hq
  have h2 := norm_add_le (gh a - transport q a (gh q)) (transport q a (gh q))
  rw [sub_add_cancel, norm_transport] at h2
  linarith

theorem le_quarter_of_sq_le {u w e : ℝ} (hw : 0 ≤ w) (he : e ≤ 1 / 16)
    (h : u ^ 2 ≤ e * w ^ 2) : u ≤ w / 4 := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (w / 4) ^ 2 < u ^ 2 := pow_lt_pow_left₀ hc (by positivity) two_ne_zero
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg w)]

/-- The played point of a step with relative precision at most `1/16` is within a quarter of
`d(q, x)` of the exact proximal point `q` of the hint. -/
theorem played_dist_le {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ h : M → ℝ}
    (hhc : GeodesicallyConvexOn X h) {η ε : ℝ} (hη : 0 < η) {x q p a b : M}
    (hstep : IsRIODStep X ℓ h η ε x q p a b) (hε16 : 2 * η * ε ≤ 1 / 16) :
    dist a q ≤ dist q x / 4 := by
  have h1 := sq_dist_le_of_isProximalPoint hU hL hκ hX hhc hη hstep.1 hstep.2.2.1
    hstep.2.2.2.2.1
  rw [dist_comm x q] at h1
  exact le_quarter_of_sq_le dist_nonneg hε16 h1

/-! ### The points of a step and a minimizer -/

/-- **The points of a step of RIOD and a minimizer.** Let `xs` minimize over `X` a convex
function `hs` whose gradient differs from that of the hint by at most `δh` at `q` and from that
of the loss by at most `δℓ` at `p`. For a step with relative precision `2 η ε ≤ 1/16`, the
distances of `q`, `a`, `p`, `b` from `xs` are bounded in terms of `d(x, xs)`, `η δh` and
`η δℓ`. -/
theorem riod_step_distances {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ h hs : M → ℝ} {g gh gs : ∀ x, T x}
    {Lℓ Lh η ε δh δℓ : ℝ} (hη : 0 < η) (hℓs : GSmoothOn X ℓ g Lℓ)
    (hℓc : GeodesicallyConvexOn X ℓ) (hhs : GSmoothOn X h gh Lh)
    (hhc : GeodesicallyConvexOn X h) (hc : GConvexOn X hs gs) {xs : M} (hxs : xs ∈ X)
    (hmin : ∀ z ∈ X, hs xs ≤ hs z) {x q p a b : M} (hstep : IsRIODStep X ℓ h η ε x q p a b)
    (hε16 : 2 * η * ε ≤ 1 / 16) (hδh : ‖gh q - gs q‖ ≤ δh) (hδℓ : ‖g p - gs p‖ ≤ δℓ) :
    dist q xs ≤ dist x xs + 2 * (η * δh) ∧ dist q x ^ 2 ≤ dist x xs ^ 2 + (η * δh) ^ 2 ∧
      dist a q ≤ dist q x / 4 ∧ dist a xs ≤ dist x xs / 4 + 5 / 4 * dist q xs ∧
      dist p xs ≤ dist x xs + 2 * (η * δℓ) ∧ dist b xs ≤ dist x xs / 4 + 5 / 4 * dist p xs := by
  obtain ⟨hq, hp, ha, hb, hva, hvb⟩ := hstep
  have hδh0 : 0 ≤ δh := (norm_nonneg _).trans hδh
  have hδℓ0 : 0 ≤ δℓ := (norm_nonneg _).trans hδℓ
  have k1 := prox_near_minimizer_aux hU hL hκ hX hη hhs hc hxs hmin hq hδh
  have k2 := prox_near_minimizer_aux hU hL hκ hX hη hℓs hc hxs hmin hp hδℓ
  obtain ⟨q1, q2⟩ := sq_add_sq_le_real (D := dist q xs) (d := dist q x) (a := dist x xs)
    (e := η * δh) dist_nonneg (by positivity) (by linarith)
  obtain ⟨p1, -⟩ := sq_add_sq_le_real (D := dist p xs) (d := dist p x) (a := dist x xs)
    (e := η * δℓ) dist_nonneg (by positivity) (by linarith)
  have q3 : dist a q ≤ dist q x / 4 := by
    have h1 := sq_dist_le_of_isProximalPoint hU hL hκ hX hhc hη hq ha hva
    rw [dist_comm x q] at h1
    exact le_quarter_of_sq_le dist_nonneg hε16 h1
  have p3 : dist b p ≤ dist p x / 4 := by
    have h1 := sq_dist_le_of_isProximalPoint hU hL hκ hX hℓc hη hp hb hvb
    rw [dist_comm x p] at h1
    exact le_quarter_of_sq_le dist_nonneg hε16 h1
  refine ⟨q1, q2, q3, ?_, p1, ?_⟩
  · have t1 := dist_triangle a q xs
    have t2 := dist_triangle q xs x
    rw [dist_comm xs x] at t2
    linarith
  · have t1 := dist_triangle b p xs
    have t2 := dist_triangle p xs x
    rw [dist_comm xs x] at t2
    linarith

/-- **Proposition 9, for each player.** For a step of RIODA with `4 η L ≤ 1` and relative
precision `2 η ε ≤ 1/16`, the distances of the points of the step from a saddle point
`(xs, ys)` are bounded by multiples of `d(x, xs)` and `d(y, ys)`. -/
theorem rioda_distances_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L η ε : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (hL0 : 0 ≤ L) (hηL : 4 * η * L ≤ 1)
    (hf : StronglyConvexConcaveOn X Y f gx gy μ) (hlip : SaddleLipschitzOn X Y gx gy L)
    {xs : M} {ys : N} (hs : IsSaddlePointOn X Y f xs ys) {x : M} {y : N} {qx px : M}
    {qy py : N} {a : M} {b : N} {x' : M} {y' : N} (hx : x ∈ X) (hy : y ∈ Y)
    (hstep : IsRIODAStep X Y f η ε x y qx px qy py a b x' y') (hε16 : 2 * η * ε ≤ 1 / 16) :
    (dist qx xs ≤ dist x xs + dist y ys / 2 ∧ dist qy ys ≤ dist y ys + dist x xs / 2) ∧
      (dist qx x ^ 2 ≤ dist x xs ^ 2 + dist y ys ^ 2 / 16 ∧
        dist qy y ^ 2 ≤ dist y ys ^ 2 + dist x xs ^ 2 / 16) ∧
      (dist a qx ≤ dist qx x / 4 ∧ dist b qy ≤ dist qy y / 4) ∧
      (dist a xs ≤ 3 / 2 * dist x xs + 5 / 8 * dist y ys ∧
        dist b ys ≤ 3 / 2 * dist y ys + 5 / 8 * dist x xs) ∧
      (dist px xs ≤ 21 / 16 * dist x xs + 3 / 4 * dist y ys ∧
        dist py ys ≤ 21 / 16 * dist y ys + 3 / 4 * dist x xs) ∧
      (dist x' xs ≤ 121 / 64 * dist x xs + 15 / 16 * dist y ys ∧
        dist y' ys ≤ 121 / 64 * dist y ys + 15 / 16 * dist x xs) := by
  obtain ⟨hsx, hsy⟩ := hstep
  have hqx : qx ∈ X := hsx.1.1
  have hpx : px ∈ X := hsx.2.1.1
  have ha : a ∈ X := hsx.2.2.1
  have hqy : qy ∈ Y := hsy.1.1
  have hpy : py ∈ Y := hsy.2.1.1
  have hb : b ∈ Y := hsy.2.2.1
  have hδ1 : ‖-gy x qy - -gy xs qy‖ ≤ L * dist x xs := by
    rw [neg_sub_neg, norm_sub_rev]
    exact hlip.2.2.2 qy hqy x hx xs hs.1
  have hδ2 : ‖-gy a py - -gy xs py‖ ≤ L * dist a xs := by
    rw [neg_sub_neg, norm_sub_rev]
    exact hlip.2.2.2 py hpy a ha xs hs.1
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := riod_step_distances hUM hLM hκ hX hη
    ((hlip.1 b hb).gSmoothOn (hf.1 b hb) hX)
    (((hf.1 b hb).gConvexOn hμ).geodesicallyConvexOn hX)
    ((hlip.1 y hy).gSmoothOn (hf.1 y hy) hX)
    (((hf.1 y hy).gConvexOn hμ).geodesicallyConvexOn hX)
    ((hf.1 ys hs.2.1).gConvexOn hμ) hs.1 hs.2.2.1 hsx hε16
    (hlip.2.2.1 qx hqx y hy ys hs.2.1) (hlip.2.2.1 px hpx b hb ys hs.2.1)
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := riod_step_distances hUN hLN hκ hY hη
    ((lipschitzGrad_neg (hlip.2.1 a ha)).gSmoothOn (hf.2 a ha) hY)
    (((hf.2 a ha).gConvexOn hμ).geodesicallyConvexOn hY)
    ((lipschitzGrad_neg (hlip.2.1 x hx)).gSmoothOn (hf.2 x hx) hY)
    (((hf.2 x hx).gConvexOn hμ).geodesicallyConvexOn hY)
    ((hf.2 xs hs.1).gConvexOn hμ) hs.2.1 (fun w hw => neg_le_neg (hs.2.2.2 w hw)) hsy hε16
    hδ1 hδ2
  have hθ0 : ∀ r : ℝ, 0 ≤ r → 0 ≤ η * (L * r) := fun r hr => by positivity
  have hθ : ∀ r : ℝ, 0 ≤ r → η * (L * r) ≤ r / 4 := fun r hr => by
    nlinarith [mul_le_mul_of_nonneg_right hηL hr]
  have hsq : ∀ r : ℝ, 0 ≤ r → (η * (L * r)) ^ 2 ≤ r ^ 2 / 16 := fun r hr => by
    have h1 := pow_le_pow_left₀ (hθ0 r hr) (hθ r hr) 2
    have h2 : (r / 4) ^ 2 = r ^ 2 / 16 := by ring
    rwa [h2] at h1
  have a1 := hθ (dist y ys) dist_nonneg
  have a2 := hθ (dist x xs) dist_nonneg
  have a3 := hθ (dist b ys) dist_nonneg
  have a4 := hθ (dist a xs) dist_nonneg
  have a5 := hsq (dist y ys) dist_nonneg
  have a6 := hsq (dist x xs) dist_nonneg
  have dqx : dist qx xs ≤ dist x xs + dist y ys / 2 := by linarith
  have dqy : dist qy ys ≤ dist y ys + dist x xs / 2 := by linarith
  have dax : dist a xs ≤ 3 / 2 * dist x xs + 5 / 8 * dist y ys := by linarith
  have dby : dist b ys ≤ 3 / 2 * dist y ys + 5 / 8 * dist x xs := by linarith
  have dpx : dist px xs ≤ 21 / 16 * dist x xs + 3 / 4 * dist y ys := by linarith
  have dpy : dist py ys ≤ 21 / 16 * dist y ys + 3 / 4 * dist x xs := by linarith
  exact ⟨⟨dqx, dqy⟩, ⟨by linarith, by linarith⟩, ⟨x3, y3⟩, ⟨dax, dby⟩, ⟨dpx, dpy⟩,
    ⟨by linarith, by linarith⟩⟩

/-! ### The precision on unconstrained problems -/

theorem one_le_unconstrained {κ R c : ℝ} (hκ : κ ≤ 0) (hc : 1 ≤ c) :
    1 ≤ c * (37 + 2385 * R ^ 2 * -κ) := by
  have hk : 0 ≤ -κ := by linarith
  have h1 : 0 ≤ 2385 * R ^ 2 * -κ := by positivity
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c - 1)
    (by linarith : (0 : ℝ) ≤ 37 + 2385 * R ^ 2 * -κ)]

/-- The relative precision of RIODA on unconstrained problems is `1 / (16 m)` with
`m = c (37 + 2385 R² |κ|)`. -/
theorem two_mul_riodaPrecisionUnconstrained {L κ R c : ℝ} (hL : 0 < L) (hκ : κ ≤ 0)
    (hc : 1 ≤ c) :
    2 * (1 / (4 * L)) * riodaPrecisionUnconstrained L κ R c =
      1 / (16 * (c * (37 + 2385 * R ^ 2 * -κ))) := by
  have hm := one_le_unconstrained (R := R) hκ hc
  rw [riodaPrecisionUnconstrained, min_eq_right (inv_le_one_of_one_le₀ hm)]
  field_simp
  ring

theorem riodaPrecisionUnconstrained_nonneg {L κ R c : ℝ} (hL : 0 < L) (hκ : κ ≤ 0)
    (hc : 1 ≤ c) : 0 ≤ riodaPrecisionUnconstrained L κ R c := by
  have hm := one_le_unconstrained (R := R) hκ hc
  rw [riodaPrecisionUnconstrained]
  exact mul_nonneg (by positivity) (le_min zero_le_one (inv_nonneg.mpr (by linarith)))

theorem two_mul_riodaPrecisionUnconstrained_le {L κ R c : ℝ} (hL : 0 < L) (hκ : κ ≤ 0)
    (hc : 1 ≤ c) : 2 * (1 / (4 * L)) * riodaPrecisionUnconstrained L κ R c ≤ 1 / 16 := by
  have hm := one_le_unconstrained (R := R) hκ hc
  rw [two_mul_riodaPrecisionUnconstrained hL hκ hc,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The arithmetic of the precision: with `e = 1 / (16 m)` and `S + 1 ≤ 4 m`,
`e / (1 - 4 e) · S ≤ 1/4`. -/
theorem unconstrained_precision_real {m S : ℝ} (hm : 1 ≤ m) (hS : S + 1 ≤ 4 * m) :
    1 / (16 * m) / (1 - 4 * (1 / (16 * m))) * S ≤ 1 / 4 := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < 4 * m - 1 := by linarith
  have h0 : 1 - 4 * (1 / (16 * m)) = (4 * m - 1) / (4 * m) := by
    field_simp
    ring
  have h1 : 1 / (16 * m) / (1 - 4 * (1 / (16 * m))) = 1 / (4 * (4 * m - 1)) := by
    rw [h0, div_div_eq_mul_div, div_eq_div_iff hm1.ne' (by positivity)]
    field_simp
    ring
  rw [h1, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **The constant of the error terms on unconstrained problems.** With `η = 1 / (4 L)`, the
precision of the algorithm, `E = (L/2) d² + e` and a gradient of norm at most `(17/4) L d`,
where `d² ≤ 2 R²`, the constant is at most `1/4`. -/
theorem unconstrained_constant_le {L κ R c Δ e dq G : ℝ} (hL : 0 < L) (hκ : κ ≤ 0)
    (hc : 1 ≤ c) (hΔc : Δ⁻¹ ≤ 2 * c) (he : 0 < e) (hd : dq ^ 2 ≤ 2 * R ^ 2)
    (hG0 : 0 ≤ G) (hG : G ≤ 17 / 4 * L * dq) :
    riodConstant (1 / (4 * L)) L κ (2 * (1 / (4 * L)) * riodaPrecisionUnconstrained L κ R c) Δ
      (L / 2 * dq ^ 2 + e) G ≤ 1 / 4 := by
  have hk : 0 ≤ -κ := by linarith
  have hm1 := one_le_unconstrained (R := R) hκ hc
  obtain ⟨E, hE⟩ : ∃ E, E = L / 2 * dq ^ 2 + e := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hG2 : G ^ 2 ≤ 289 / 16 * L ^ 2 * dq ^ 2 := by
    calc G ^ 2 ≤ (17 / 4 * L * dq) ^ 2 := pow_le_pow_left₀ hG0 hG 2
      _ = 289 / 16 * L ^ 2 * dq ^ 2 := by ring
  have t1 : 2 * (1 / (4 * L)) * G ^ 2 * E⁻¹ ≤ 289 / 16 := by
    have h1 : 2 * (1 / (4 * L)) * G ^ 2 ≤ 289 / 16 * E := by
      have h2 : 2 * (1 / (4 * L)) * G ^ 2 = G ^ 2 / (2 * L) := by
        field_simp
        ring
      rw [h2, div_le_iff₀ (by positivity), hE]
      nlinarith [mul_pos hL he]
    calc 2 * (1 / (4 * L)) * G ^ 2 * E⁻¹ ≤ 289 / 16 * E * E⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hE0.le)
      _ = 289 / 16 := by rw [mul_assoc, mul_inv_cancel₀ hE0.ne', mul_one]
  have t2 : 2 * (1 / (4 * L)) * G ^ 2 * (48 * -κ * (1 / (4 * L))) ≤
      867 / 4 * (-κ * R ^ 2) := by
    have h1 : 2 * (1 / (4 * L)) * G ^ 2 * (48 * -κ * (1 / (4 * L))) =
        6 * -κ * (G ^ 2 / L ^ 2) := by
      field_simp
      ring
    have h2 : G ^ 2 / L ^ 2 ≤ 289 / 16 * dq ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 6 * -κ),
      mul_le_mul_of_nonneg_left hd hk]
  have hW : 4 + 2 * (1 / (4 * L)) * G ^ 2 * (E⁻¹ + 48 * -κ * (1 / (4 * L))) ≤
      353 / 16 + 867 / 4 * (-κ * R ^ 2) := by
    have h1 : 2 * (1 / (4 * L)) * G ^ 2 * (E⁻¹ + 48 * -κ * (1 / (4 * L))) =
        2 * (1 / (4 * L)) * G ^ 2 * E⁻¹ +
          2 * (1 / (4 * L)) * G ^ 2 * (48 * -κ * (1 / (4 * L))) := by ring
    linarith
  have hW0 : 0 ≤ 4 + 2 * (1 / (4 * L)) * G ^ 2 * (E⁻¹ + 48 * -κ * (1 / (4 * L))) := by
    positivity
  have h8 : 8 * (1 / (4 * L)) ^ 2 * L ^ 2 = 1 / 2 := by
    field_simp
    norm_num
  rw [riodConstant, two_mul_riodaPrecisionUnconstrained hL hκ hc, ← hE, h8]
  refine unconstrained_precision_real hm1 ?_
  have hΔW : Δ⁻¹ * (4 + 2 * (1 / (4 * L)) * G ^ 2 * (E⁻¹ + 48 * -κ * (1 / (4 * L)))) ≤
      2 * c * (353 / 16 + 867 / 4 * (-κ * R ^ 2)) :=
    mul_le_mul hΔc hW hW0 (by linarith)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (mul_nonneg hk (sq_nonneg R))]

/-- The arithmetic of a step on an unconstrained problem. Retain the
negative squared displacements of the two exact hint minimizers. -/
theorem unconstrained_assembly {L eb Δ Cx Cy Qx Qy Qx' Qy' e base lhs : ℝ} (hL : 0 ≤ L)
    (hCx : Cx ≤ 1 / 4) (hCy : Cy ≤ 1 / 4) (heb : eb ≤ 1 / 16) (hΔ : Δ ≤ 1) (hQx : 0 ≤ Qx)
    (hQy : 0 ≤ Qy) (hQx' : 0 ≤ Qx') (hQy' : 0 ≤ Qy') (he : 0 ≤ e)
    (h : lhs ≤ base + (L + 2 * L * (Cx - 3 / 4)) * Qx' + (L + 2 * L * (Cy - 3 / 4)) * Qy' +
      (L * (1 + 2 * eb) + 2 * L * (Cx - 1)) * Qx + (L * (1 + 2 * eb) + 2 * L * (Cy - 1)) * Qy +
      (L / 2 * Qx + e + (L / 2 * Qy + e)) * Δ / 2) :
    lhs + L / 8 * (Qx + Qy) ≤ base + e := by
  have k1 : (L + 2 * L * (Cx - 3 / 4)) * Qx' ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mul_nonneg hL (by linarith : (0 : ℝ) ≤ 1 / 4 - Cx)]) hQx'
  have k2 : (L + 2 * L * (Cy - 3 / 4)) * Qy' ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mul_nonneg hL (by linarith : (0 : ℝ) ≤ 1 / 4 - Cy)]) hQy'
  have k3 : (L * (1 + 2 * eb) + 2 * L * (Cx - 1)) * Qx + L / 2 * Qx * Δ / 2 + L / 8 * Qx ≤ 0 := by
    have e3 : (L * (1 + 2 * eb) + 2 * L * (Cx - 1)) * Qx + L / 2 * Qx * Δ / 2 + L / 8 * Qx =
        L * Qx * (2 * eb + 2 * Cx - 7 / 8 + Δ / 4) := by ring
    rw [e3]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL hQx) (by linarith)
  have k4 : (L * (1 + 2 * eb) + 2 * L * (Cy - 1)) * Qy + L / 2 * Qy * Δ / 2 + L / 8 * Qy ≤ 0 := by
    have e3 : (L * (1 + 2 * eb) + 2 * L * (Cy - 1)) * Qy + L / 2 * Qy * Δ / 2 + L / 8 * Qy =
        L * Qy * (2 * eb + 2 * Cy - 7 / 8 + Δ / 4) := by ring
    rw [e3]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL hQy) (by linarith)
  have k5 : e * Δ ≤ e := mul_le_of_le_one_right he hΔ
  have e6 : (L / 2 * Qx + e + (L / 2 * Qy + e)) * Δ / 2 =
      L / 2 * Qx * Δ / 2 + L / 2 * Qy * Δ / 2 + e * Δ := by ring
  rw [e6] at h
  linarith

/-! ### One step -/

/-- **One step of RIODA on an unconstrained problem** (display (36) of the paper). Let the
partial gradients of the hints at the exact proximal points have norms at most `4 L d(qx, x)`
and `4 L d(qy, y)`, as they do at interior points, and let `d(qx, x)²` and `d(qy, y)²` be at
most `2 ρ²`. With `η = 1 / (4 L)` and the precision of the algorithm for the radius `ρ` and a
number `c ≥ 1`, for `(2 c)⁻¹ ≤ Δ ≤ 1` and all `(u, v) ∈ X × Y`,
`f(a, v) - f(u, b) + (L/8)(d(qx,x)² + d(qy,y)²) ≤
  2 L (d(x, u)² + d(y, v)² + (Δ - 1 - μ / (8 L)) (d(x', u)² + d(y', v)²))`. -/
theorem rioda_unconstrained_step_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin)
    (hLN : CosineLower N κmax) (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L ρ c Δ : ℝ}
    (hL : 0 < L) (hμ : 0 ≤ μ) (hμL : μ ≤ 4 * L) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {x : M} {y : N} {qx px : M} {qy py : N} {a : M}
    {b : N} {x' : M} {y' : N} (hx : x ∈ X) (hy : y ∈ Y)
    (hstep : IsRIODAStep X Y f (1 / (4 * L)) (riodaPrecisionUnconstrained L κmin ρ c) x y qx px
      qy py a b x' y')
    (hgx : ‖gx qx y‖ ≤ 4 * L * dist qx x) (hgy : ‖gy x qy‖ ≤ 4 * L * dist qy y) (hc : 1 ≤ c)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hΔc : Δ⁻¹ ≤ 2 * c) (hdx : dist qx x ^ 2 ≤ 2 * ρ ^ 2)
    (hdy : dist qy y ^ 2 ≤ 2 * ρ ^ 2) {u : M} {v : N} (hu : u ∈ X) (hv : v ∈ Y) :
    f a v - f u b + L / 8 * (dist qx x ^ 2 + dist qy y ^ 2) ≤
      2 * L * (dist x u ^ 2 + dist y v ^ 2 +
        (Δ - 1 - μ / (8 * L)) * (dist x' u ^ 2 + dist y' v ^ 2)) := by
  have hη : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hε0 := riodaPrecisionUnconstrained_nonneg (R := ρ) hL hκmin hc
  have hε16 := two_mul_riodaPrecisionUnconstrained_le (R := ρ) hL hκmin hc
  have hμη : μ * (1 / (4 * L)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact hμL
  have aqx : dist a qx ≤ dist qx x / 4 :=
    played_dist_le hUM hLM hκ hX (((hf.1 y hy).gConvexOn hμ).geodesicallyConvexOn hX) hη
      hstep.1 hε16
  have bqy : dist b qy ≤ dist qy y / 4 :=
    played_dist_le hUN hLN hκ hY (((hf.2 x hx).gConvexOn hμ).geodesicallyConvexOn hY) hη
      hstep.2 hε16
  have ha : a ∈ X := hstep.1.2.2.1
  have hb : b ∈ Y := hstep.2.2.2.1
  have hqx : qx ∈ X := hstep.1.1.1
  have hqy : qy ∈ Y := hstep.2.1.1
  -- the gradients of the hints at the played points
  have Gx : ‖gx a y‖ ≤ 17 / 4 * L * dist qx x := by
    have h1 : ‖gx a y‖ ≤ L * dist a qx + ‖gx qx y‖ :=
      norm_grad_le_of_lipschitz (hlip.1 y hy) hqx ha
    have h2 := mul_le_mul_of_nonneg_left aqx hL.le
    linarith
  have Gy : ‖gy x b‖ ≤ 17 / 4 * L * dist qy y := by
    have h1 : ‖gy x b‖ ≤ L * dist b qy + ‖gy x qy‖ :=
      norm_grad_le_of_lipschitz (hlip.2.1 x hx) hqy hb
    have h2 := mul_le_mul_of_nonneg_left bqy hL.le
    linarith
  refine le_of_forall_pos_le_add fun e he => ?_
  have Cx := unconstrained_constant_le (R := ρ) hL hκmin hc hΔc he hdx (norm_nonneg _) Gx
  have Cy := unconstrained_constant_le (R := ρ) hL hκmin hc hΔc he hdy (norm_nonneg _) Gy
  have h := reduction_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hη hμ hμη hL.le hf hlip hx hy
    hstep hε0 (by linarith) hΔ hΔ1 (Ex := L / 2 * dist qx x ^ 2 + e)
    (Ey := L / 2 * dist qy y ^ 2 + e) (by positivity) (by positivity) hu hv
  have e1 : 1 / (2 * (1 / (4 * L))) = 2 * L := by
    field_simp
    norm_num
  have e2 : μ * (1 / (4 * L)) / 2 = μ / (8 * L) := by
    field_simp
    ring
  rw [e1, e2] at h
  exact unconstrained_assembly hL.le Cx Cy hε16 hΔ1 (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) he.le h

/-- With the precision for a bound `R` with `d(x, xs)² + d(y, ys)² ≤ 2 R²`, the distances from
the exact proximal points of the hints satisfy `d(qx, x)² ≤ 2 R²` and `d(qy, y)² ≤ 2 R²`. -/
theorem unconstrained_dq_le {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X)
    (hY : GConvexSet Y) {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y}
    {μ L R c : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {xs : M} {ys : N}
    (hs : IsSaddlePointOn X Y f xs ys) {x : M} {y : N} {qx px : M} {qy py : N} {a : M} {b : N}
    {x' : M} {y' : N} (hx : x ∈ X) (hy : y ∈ Y)
    (hstep : IsRIODAStep X Y f (1 / (4 * L)) (riodaPrecisionUnconstrained L κmin R c) x y qx px
      qy py a b x' y')
    (hc : 1 ≤ c) (hA : dist x xs ^ 2 + dist y ys ^ 2 ≤ 2 * R ^ 2) :
    dist qx x ^ 2 ≤ 2 * R ^ 2 ∧ dist qy y ^ 2 ≤ 2 * R ^ 2 := by
  have hη : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hηL : 4 * (1 / (4 * L)) * L ≤ 1 := by
    have : 4 * (1 / (4 * L)) * L = 1 := by field_simp
    exact this.le
  obtain ⟨-, ⟨sqx, sqy⟩, -, -, -, -⟩ := rioda_distances_aux hUM hLM hUN hLN hκ hX hY hη hμ hL.le
    hηL hf hlip hs hx hy hstep (two_mul_riodaPrecisionUnconstrained_le (R := R) hL hκmin hc)
  exact ⟨by nlinarith [sq_nonneg (dist y ys)], by nlinarith [sq_nonneg (dist x xs)]⟩

/-- If `ρ` is at least the distances from the secondary points to the played points, the
distances from the exact proximal points of the hints satisfy `d(qx, x)² ≤ 2 ρ²` and
`d(qy, y)² ≤ 2 ρ²`. -/
theorem unconstrained_dq_le_of_played {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X)
    (hY : GConvexSet Y) {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y}
    {μ L ρ c : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    {x : M} {y : N} {qx px : M} {qy py : N} {a : M} {b : N} {x' : M} {y' : N} (hx : x ∈ X)
    (hy : y ∈ Y)
    (hstep : IsRIODAStep X Y f (1 / (4 * L)) (riodaPrecisionUnconstrained L κmin ρ c) x y qx px
      qy py a b x' y')
    (hc : 1 ≤ c) (hρx : dist x a ≤ ρ) (hρy : dist y b ≤ ρ) :
    dist qx x ^ 2 ≤ 2 * ρ ^ 2 ∧ dist qy y ^ 2 ≤ 2 * ρ ^ 2 := by
  have hη : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hε16 := two_mul_riodaPrecisionUnconstrained_le (R := ρ) hL hκmin hc
  have aqx : dist a qx ≤ dist qx x / 4 :=
    played_dist_le hUM hLM hκ hX (((hf.1 y hy).gConvexOn hμ).geodesicallyConvexOn hX) hη
      hstep.1 hε16
  have bqy : dist b qy ≤ dist qy y / 4 :=
    played_dist_le hUN hLN hκ hY (((hf.2 x hx).gConvexOn hμ).geodesicallyConvexOn hY) hη
      hstep.2 hε16
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans hρx
  have t1 := dist_triangle qx a x
  have t2 := dist_triangle qy b y
  rw [dist_comm qx a, dist_comm a x] at t1
  rw [dist_comm qy b, dist_comm b y] at t2
  have h1 : dist qx x ≤ 4 / 3 * ρ := by linarith
  have h2 : dist qy y ≤ 4 / 3 * ρ := by linarith
  have h3 := pow_le_pow_left₀ dist_nonneg h1 2
  have h4 := pow_le_pow_left₀ dist_nonneg h2 2
  exact ⟨by nlinarith [sq_nonneg ρ], by nlinarith [sq_nonneg ρ]⟩

/-- **A round of RIODA on an unconstrained problem.** Let the sets contain the closed balls of
radius `3 R` around the saddle point, let `d(x, xs)² + d(y, ys)² ≤ 2 R²`, and let the precision
be that of the algorithm for a radius `ρ` with `d(qx, x)², d(qy, y)² ≤ 2 ρ²`. Then the exact
proximal points of the hints are interior points, the played points lie in the balls of radius
`3 R` around the saddle point, and the inequality of the step holds with a
credit for the observable gradients at the secondary pair. -/
theorem rioda_unconstrained_credit [HasExpMap M T] [HasExpMap N S] {κmin κmax : ℝ}
    (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax) (hHM : HessianBound M κmin κmax)
    (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax) (hHN : HessianBound N κmin κmax)
    (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X)
    (hY : GConvexSet Y) {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y}
    {μ L R ρ c Δ : ℝ} (hL : 0 < L) (hR : 0 < R) (hμ : 0 ≤ μ) (hμL : μ ≤ 4 * L)
    (hf : StronglyConvexConcaveOn X Y f gx gy μ) (hlip : SaddleLipschitzOn X Y gx gy L)
    {xs : M} {ys : N} (hs : IsSaddlePointOn X Y f xs ys)
    (hBX : Metric.closedBall xs (3 * R) ⊆ X) (hBY : Metric.closedBall ys (3 * R) ⊆ Y) {x : M}
    {y : N} {qx px : M} {qy py : N} {a : M} {b : N} {x' : M} {y' : N} (hx : x ∈ X)
    (hy : y ∈ Y)
    (hstep : IsRIODAStep X Y f (1 / (4 * L)) (riodaPrecisionUnconstrained L κmin ρ c) x y qx px
      qy py a b x' y')
    (hc : 1 ≤ c) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hΔc : Δ⁻¹ ≤ 2 * c)
    (hA : dist x xs ^ 2 + dist y ys ^ 2 ≤ 2 * R ^ 2)
    (hdq : dist qx x ^ 2 ≤ 2 * ρ ^ 2 ∧ dist qy y ^ 2 ≤ 2 * ρ ^ 2) :
    dist a xs ≤ 3 * R ∧ dist b ys ≤ 3 * R ∧ ∀ u ∈ X, ∀ v ∈ Y,
      f a v - f u b + L / 16 * (1 / (4 * L) * max ‖gx x y‖ ‖gy x y‖) ^ 2 ≤
      2 * L * (dist x u ^ 2 + dist y v ^ 2 +
        (Δ - 1 - μ / (8 * L)) * (dist x' u ^ 2 + dist y' v ^ 2)) := by
  have hη : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hε16 := two_mul_riodaPrecisionUnconstrained_le (R := ρ) hL hκmin hc
  have hηL : 4 * (1 / (4 * L)) * L ≤ 1 := by
    have : 4 * (1 / (4 * L)) * L = 1 := by field_simp
    exact this.le
  obtain ⟨⟨dqx, dqy⟩, -, -, ⟨dax, dby⟩, -, -⟩ := rioda_distances_aux hUM hLM hUN hLN hκ hX hY
    hη hμ hL.le hηL hf hlip hs hx hy hstep hε16
  have hS : dist x xs + dist y ys ≤ 2 * R := by
    have h1 : (dist x xs + dist y ys) ^ 2 ≤ (2 * R) ^ 2 := by
      nlinarith [sq_nonneg (dist x xs - dist y ys)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have hqxB : Metric.closedBall qx R ⊆ X :=
    (Metric.closedBall_subset_closedBall'
      (by linarith [dist_nonneg (x := y) (y := ys)])).trans hBX
  have hqyB : Metric.closedBall qy R ⊆ Y :=
    (Metric.closedBall_subset_closedBall'
      (by linarith [dist_nonneg (x := x) (y := xs)])).trans hBY
  have hinv : (1 / (4 * L))⁻¹ = 4 * L := by rw [one_div, inv_inv]
  have hgx : ‖gx qx y‖ = 4 * L * dist qx x := by
    have h1 : gx qx y = (1 / (4 * L))⁻¹ • logMap qx x :=
      prox_gradient_of_ball_subset hUM hX ((hlip.1 y hy).gSmoothOn (hf.1 y hy) hX) hη
        hstep.1.1 hR hqxB
    rw [h1, norm_smul, norm_logMap, Real.norm_eq_abs, hinv, abs_of_pos (by positivity)]
  have hgy : ‖gy x qy‖ = 4 * L * dist qy y := by
    have h1 : -gy x qy = (1 / (4 * L))⁻¹ • logMap qy y :=
      prox_gradient_of_ball_subset hUN hY
        ((lipschitzGrad_neg (hlip.2.1 x hx)).gSmoothOn (hf.2 x hx) hY) hη hstep.2.1 hR hqyB
    rw [← norm_neg, h1, norm_smul, norm_logMap, Real.norm_eq_abs, hinv,
      abs_of_pos (by positivity)]
  have hdx0 : 0 ≤ dist x xs := dist_nonneg
  have hdy0 : 0 ≤ dist y ys := dist_nonneg
  have hr : 1 / (4 * L) * max ‖gx x y‖ ‖gy x y‖ ≤ 5 / 4 * max (dist qx x) (dist qy y) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    apply max_le
    · have h := norm_grad_le_of_lipschitz (hlip.1 y hy) hstep.1.1.1 hx
      rw [dist_comm x qx, hgx] at h
      linarith only [h, mul_le_mul_of_nonneg_left (le_max_left (dist qx x) (dist qy y)) hL.le]
    · have h := norm_grad_le_of_lipschitz (hlip.2.1 x hx) hstep.2.1.1 hy
      rw [dist_comm y qy, hgy] at h
      linarith only [h, mul_le_mul_of_nonneg_left (le_max_right (dist qx x) (dist qy y)) hL.le]
  have hs : (1 / (4 * L) * max ‖gx x y‖ ‖gy x y‖) ^ 2 ≤ 2 * (dist qx x ^ 2 + dist qy y ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) hr 2).trans ?_
    rcases max_choice (dist qx x) (dist qy y) with h|h <;> rw [h] <;>
      linarith only [sq_nonneg (dist qx x), sq_nonneg (dist qy y)]
  refine ⟨by linarith, by linarith, fun u hu v hv => le_trans ?_
    (rioda_unconstrained_step_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hμ hμL hf hlip hx hy
      hstep hgx.le hgy.le hc hΔ hΔ1 hΔc hdq.1 hdq.2 hu hv)⟩
  linarith only [mul_le_mul_of_nonneg_left hs hL.le]

/-- The version of the round without the pilot term. -/
theorem rioda_unconstrained_round [HasExpMap M T] [HasExpMap N S] {κmin κmax : ℝ}
    (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax) (hHM : HessianBound M κmin κmax)
    (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax) (hHN : HessianBound N κmin κmax)
    (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X)
    (hY : GConvexSet Y) {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y}
    {μ L R ρ c Δ : ℝ} (hL : 0 < L) (hR : 0 < R) (hμ : 0 ≤ μ) (hμL : μ ≤ 4 * L)
    (hf : StronglyConvexConcaveOn X Y f gx gy μ) (hlip : SaddleLipschitzOn X Y gx gy L)
    {xs : M} {ys : N} (hs : IsSaddlePointOn X Y f xs ys)
    (hBX : Metric.closedBall xs (3 * R) ⊆ X) (hBY : Metric.closedBall ys (3 * R) ⊆ Y) {x : M}
    {y : N} {qx px : M} {qy py : N} {a : M} {b : N} {x' : M} {y' : N} (hx : x ∈ X)
    (hy : y ∈ Y)
    (hstep : IsRIODAStep X Y f (1 / (4 * L)) (riodaPrecisionUnconstrained L κmin ρ c) x y qx px
      qy py a b x' y')
    (hc : 1 ≤ c) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hΔc : Δ⁻¹ ≤ 2 * c)
    (hA : dist x xs ^ 2 + dist y ys ^ 2 ≤ 2 * R ^ 2)
    (hdq : dist qx x ^ 2 ≤ 2 * ρ ^ 2 ∧ dist qy y ^ 2 ≤ 2 * ρ ^ 2) :
    dist a xs ≤ 3 * R ∧ dist b ys ≤ 3 * R ∧ ∀ u ∈ X, ∀ v ∈ Y, f a v - f u b ≤
      2 * L * (dist x u ^ 2 + dist y v ^ 2 +
        (Δ - 1 - μ / (8 * L)) * (dist x' u ^ 2 + dist y' v ^ 2)) := by
  obtain ⟨ha,hb,H⟩ := rioda_unconstrained_credit hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hR
    hμ hμL hf hlip hs hBX hBY hx hy hstep hc hΔ hΔ1 hΔc hA hdq
  exact ⟨ha,hb,fun u hu v hv => (le_add_of_nonneg_right (by positivity)).trans (H u hu v hv)⟩

/-! ### Theorem 5 -/

/-- The invariant of the convex case: one more round. -/
theorem convex_invariant_step {A A' A0 c g : ℝ} {t : ℕ} (hc : 0 < c) (hg : 0 ≤ g)
    (hstep : g ≤ c * (A + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A'))
    (hinv : A * ((t : ℝ) + 2) ≤ 2 * A0 * ((t : ℝ) + 1)) :
    A' * ((t : ℝ) + 3) ≤ 2 * A0 * ((t : ℝ) + 2) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : 0 ≤ A + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A' :=
    nonneg_of_mul_nonneg_right (hg.trans hstep) hc
  have h2 : (0 : ℝ) < ((t : ℝ) + 2) ^ 2 := by positivity
  have h3 : (((t : ℝ) + 2) ^ 2)⁻¹ * ((t : ℝ) + 2) ^ 2 = 1 := inv_mul_cancel₀ h2.ne'
  have h4 : ((t : ℝ) + 1) * ((t : ℝ) + 3) * A' ≤ ((t : ℝ) + 2) ^ 2 * A := by
    have h5 := mul_nonneg h1 h2.le
    have h6 : (A + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A') * ((t : ℝ) + 2) ^ 2 =
        ((t : ℝ) + 2) ^ 2 * A +
          ((((t : ℝ) + 2) ^ 2)⁻¹ * ((t : ℝ) + 2) ^ 2 - ((t : ℝ) + 2) ^ 2) * A' := by ring
    rw [h6, h3] at h5
    nlinarith
  have h7 : ((t : ℝ) + 1) * (A' * ((t : ℝ) + 3)) ≤
      ((t : ℝ) + 1) * (2 * A0 * ((t : ℝ) + 2)) := by
    have h8 := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ (t : ℝ) + 2)
    nlinarith
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- **Theorem 5 for convex-concave functions.** The radius `ρ t` of the precision of round `t`
has to satisfy `d(qx_t, x_t)², d(qy_t, y_t)² ≤ 2 ρ_t²` whenever
`d(x_t, xs)² + d(y_t, ys)² ≤ 2 R²`. -/
theorem rioda_unconstrained_convex_aux [HasExpMap M T] [HasExpMap N S] {κmin κmax : ℝ}
    (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax) (hHM : HessianBound M κmin κmax)
    (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax) (hHN : HessianBound N κmin κmax)
    (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X)
    (hY : GConvexSet Y) {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y}
    {L R : ℝ} {ρ : ℕ → ℝ} (hL : 0 < L) (hR : 0 < R)
    (hf : StronglyConvexConcaveOn X Y f gx gy 0) (hlip : SaddleLipschitzOn X Y gx gy L)
    {xs : M} {ys : N} (hs : IsSaddlePointOn X Y f xs ys)
    (hBX : Metric.closedBall xs (3 * R) ⊆ X) (hBY : Metric.closedBall ys (3 * R) ⊆ Y)
    {x : ℕ → M} {y : ℕ → N} {qx px : ℕ → M} {qy py : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsRIODARun X Y f (1 / (4 * L))
      (fun t => riodaPrecisionUnconstrained L κmin (ρ t) (2 * ((t : ℝ) + 2) ^ 2)) x y qx px qy
      py a b)
    (hρ : ∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 →
      dist (qx t) (x t) ^ 2 ≤ 2 * ρ t ^ 2 ∧ dist (qy t) (y t) ^ 2 ≤ 2 * ρ t ^ 2)
    (h0 : dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2) :
    (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
        2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
      (∀ t, dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R) ∧
      ∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
          f xs (geodesicAverage (fun _ => 1) b t)) ≤
        4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) := by
  have hA0 : 0 ≤ dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 := by positivity
  have hround : ∀ t : ℕ, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 →
      dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R ∧ ∀ u ∈ X, ∀ v ∈ Y,
        f (a t) v - f u (b t) ≤ 2 * L * (dist (x t) u ^ 2 + dist (y t) v ^ 2 +
          ((((t : ℝ) + 2) ^ 2)⁻¹ - 1 - 0 / (8 * L)) *
            (dist (x (t + 1)) u ^ 2 + dist (y (t + 1)) v ^ 2)) := by
    intro t hA
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact rioda_unconstrained_round hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hR le_rfl
      (by linarith) hf hlip hs hBX hBY (hrun.mem t).1 (hrun.mem t).2.1 (hrun.2.2 t)
      (by nlinarith) (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))
      (by rw [inv_inv]; nlinarith) hA (hρ t hA)
  have hgap : ∀ t, 0 ≤ f (a t) ys - f xs (b t) := fun t =>
    saddle_gap_nonneg hs (hrun.mem t).2.2.1 (hrun.mem t).2.2.2
  -- the invariant
  have hinv : ∀ t : ℕ, (dist (x t) xs ^ 2 + dist (y t) ys ^ 2) * ((t : ℝ) + 2) ≤
      2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) * ((t : ℝ) + 1) := by
    intro t
    induction t with
    | zero =>
      rw [Nat.cast_zero]
      linarith
    | succ t ih =>
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hAt : dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 := by
        have h1 : (dist (x t) xs ^ 2 + dist (y t) ys ^ 2) * ((t : ℝ) + 2) ≤
            2 * R ^ 2 * ((t : ℝ) + 2) := by nlinarith
        exact le_of_mul_le_mul_right h1 (by positivity)
      have hst := (hround t hAt).2.2 xs hs.1 ys hs.2.1
      simp only [zero_div, sub_zero] at hst
      have h2 := convex_invariant_step (by positivity : (0 : ℝ) < 2 * L) (hgap t) hst ih
      have e1 : ((t + 1 : ℕ) : ℝ) + 2 = (t : ℝ) + 3 := by push_cast; ring
      have e2 : ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := by push_cast; ring
      rw [e1, e2]
      exact h2
  have hbound : ∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
      2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : (dist (x t) xs ^ 2 + dist (y t) ys ^ 2) * ((t : ℝ) + 2) ≤
        2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) * ((t : ℝ) + 2) := by
      nlinarith [hinv t]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hall : ∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 := fun t => by
    linarith [hbound t]
  refine ⟨hbound, fun t => ⟨(hround t (hall t)).1, (hround t (hall t)).2.1⟩, fun t => ?_⟩
  have hrec := convex_recursion (A := fun t => dist (x t) xs ^ 2 + dist (y t) ys ^ 2)
    (g := fun t => f (a t) ys - f xs (b t)) (c := 2 * L) (e := 0) (by positivity) le_rfl
    (fun t => by positivity) hgap fun t => by
      have h := (hround t (hall t)).2.2 xs hs.1 ys hs.2.1
      simp only [zero_div, sub_zero] at h
      rw [zero_mul, add_zero]
      exact h
  have h1 := average_gap_le hX hY hf (fun t => (hrun.mem t).2.2.1)
    (fun t => (hrun.mem t).2.2.2) hs.1 hs.2.1 t
  have h2 := hrec.2 (t + 1)
  linarith

/-- **Theorem 5 for strongly convex-concave functions.** The radius `ρ t` of the precision of
round `t` has to satisfy `d(qx_t, x_t)², d(qy_t, y_t)² ≤ 2 ρ_t²` whenever
`d(x_t, xs)² + d(y_t, ys)² ≤ 2 R²`. -/
theorem rioda_unconstrained_stronglyConvex_aux [HasExpMap M T] [HasExpMap N S]
    {κmin κmax : ℝ} (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax)
    (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y) {f : M → N → ℝ}
    {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L R : ℝ} {ρ : ℕ → ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hR : 0 < R) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {xs : M} {ys : N}
    (hs : IsSaddlePointOn X Y f xs ys) (hBX : Metric.closedBall xs (3 * R) ⊆ X)
    (hBY : Metric.closedBall ys (3 * R) ⊆ Y) {x : ℕ → M} {y : ℕ → N} {qx px : ℕ → M}
    {qy py : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsRIODARun X Y f (1 / (4 * L))
      (fun t => riodaPrecisionUnconstrained L κmin (ρ t) (8 * L / μ)) x y qx px qy py a b)
    (hρ : ∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 →
      dist (qx t) (x t) ^ 2 ≤ 2 * ρ t ^ 2 ∧ dist (qy t) (y t) ^ 2 ≤ 2 * ρ t ^ 2)
    (h0 : dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2) :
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
        f (a t) ys - f xs (b t) ≤ ε₀ := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hA0 : 0 ≤ dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 := by positivity
  have hr : 0 < μ / (16 * L) := by positivity
  have hq0 : 0 < (1 + μ / (16 * L))⁻¹ := by positivity
  have hq1 : (1 + μ / (16 * L))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hround : ∀ t : ℕ, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 →
      dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R ∧ ∀ u ∈ X, ∀ v ∈ Y,
        f (a t) v - f u (b t) ≤ 2 * L * (dist (x t) u ^ 2 + dist (y t) v ^ 2 +
          (μ / (16 * L) - 1 - μ / (8 * L)) *
            (dist (x (t + 1)) u ^ 2 + dist (y (t + 1)) v ^ 2)) := by
    intro t hA
    refine rioda_unconstrained_round hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hR hμ.le
      (by linarith) hf hlip hs hBX hBY (hrun.mem t).1 (hrun.mem t).2.1 (hrun.2.2 t) ?_ hr ?_ ?_
      hA (hρ t hA)
    · rw [le_div_iff₀ hμ]
      linarith
    · rw [div_le_one (by positivity)]
      linarith
    · rw [inv_div]
      apply le_of_eq
      ring
  have hgap : ∀ t, 0 ≤ f (a t) ys - f xs (b t) := fun t =>
    saddle_gap_nonneg hs (hrun.mem t).2.2.1 (hrun.mem t).2.2.2
  have he : μ / (16 * L) - 1 - μ / (8 * L) = -(1 + μ / (16 * L)) := by
    field_simp
    ring
  have hinv : ∀ t : ℕ, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
      ((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hAt : dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 := by
        have h1 : ((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) ≤
            dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 :=
          mul_le_of_le_one_left hA0 (pow_le_one₀ hq0.le hq1)
        nlinarith [sq_nonneg R]
      have hst := (hround t hAt).2.2 xs hs.1 ys hs.2.1
      rw [he] at hst
      have h1 := nonneg_of_mul_nonneg_right ((hgap t).trans hst)
        (by positivity : (0 : ℝ) < 2 * L)
      have h2 : dist (x (t + 1)) xs ^ 2 + dist (y (t + 1)) ys ^ 2 ≤
          (1 + μ / (16 * L))⁻¹ * (dist (x t) xs ^ 2 + dist (y t) ys ^ 2) := by
        rw [le_inv_mul_iff₀ (by positivity)]
        linarith
      have h3 := mul_le_mul_of_nonneg_left ih hq0.le
      have h4 : ((1 + μ / (16 * L))⁻¹) ^ (t + 1) *
          (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) = (1 + μ / (16 * L))⁻¹ *
            (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) := by
        rw [pow_succ]
        ring
      rw [h4]
      exact h2.trans h3
  have hall : ∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 := fun t => by
    have h1 : ((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) ≤
        dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 :=
      mul_le_of_le_one_left hA0 (pow_le_one₀ hq0.le hq1)
    nlinarith [sq_nonneg R, hinv t]
  have hgapt : ∀ t, f (a t) ys - f xs (b t) ≤
      2 * L * (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) := by
    intro t
    have hst := (hround t (hall t)).2.2 xs hs.1 ys hs.2.1
    rw [he] at hst
    have h1 : 0 ≤ (1 + μ / (16 * L)) *
        (dist (x (t + 1)) xs ^ 2 + dist (y (t + 1)) ys ^ 2) := by positivity
    have h2 : 2 * L * (dist (x t) xs ^ 2 + dist (y t) ys ^ 2 +
        -(1 + μ / (16 * L)) * (dist (x (t + 1)) xs ^ 2 + dist (y (t + 1)) ys ^ 2)) ≤
        2 * L * (dist (x t) xs ^ 2 + dist (y t) ys ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hst.trans (h2.trans (mul_le_mul_of_nonneg_left (hinv t) (by positivity)))
  have h3 : ∀ t : ℕ, ((1 + μ / (16 * L))⁻¹) ^ t *
      (2 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) =
      2 * L * (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) :=
    fun t => by ring
  refine ⟨hinv, fun t => ⟨(hround t (hall t)).1, (hround t (hall t)).2.1⟩, hgapt,
    fun ε₀ t hε₀ ht => ?_, fun ε₀ t hε₀ hbig ht => ?_⟩
  · have h2 := rate_pow_le_of_log hμ hμL
      (B := 2 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) (by positivity) hε₀ t ht
    rw [h3] at h2
    exact (hgapt t).trans h2
  · have h2 := rate_pow_le_of_log_succ hμ hμL (B := 2 * L * R ^ 2) (by positivity) hε₀ hbig t
      ht
    have h4 : ((1 + μ / (16 * L))⁻¹) ^ t *
        (2 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ≤
        ((1 + μ / (16 * L))⁻¹) ^ t * (2 * L * R ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (by positivity))
        (pow_nonneg hq0.le t)
    rw [h3] at h4
    exact (hgapt t).trans (h4.trans h2)

end Lemmata.RiemannianOptimism
