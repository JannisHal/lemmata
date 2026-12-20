module

public import Lemmata.RiemannianMinMax.WeakCouplingDefs

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {X : Set M} {Y : Set N} {f : M → N → ℝ}

/-- Transfer a comparator gap from the regularized payoff. The output's penalties provide a
credit, and no optimizing response needs to be attained. -/
theorem regularization_gap {νx νy ε : ℝ} {a x : M} {b y : N}
    (h : IsApproxSaddlePointOn X Y (regularizedPayoff f νx νy a b) ε x y) :
    ∀ p ∈ X, ∀ q ∈ Y, f x q - f p y ≤ ε +
      νx * (dist p a ^ 2 - dist x a ^ 2) / 2 + νy * (dist q b ^ 2 - dist y b ^ 2) / 2 := by
  intro p hp q hq
  have hh := h.2.2 p hp q hq
  dsimp only [regularizedPayoff] at hh
  linarith only [hh]

/-- **Corollary 12, comparison transfer.** A half-accurate saddle of the regularized payoff
is accurate for the original problem, for the paper's `νx = νy = ε/(2 D²)`. -/
theorem regularization_accuracy {D ε : ℝ} (hD : 0 < D) (hε : 0 ≤ ε) {a x : M} {b y : N}
    (hX : ∀ p ∈ X, dist p a ≤ D) (hY : ∀ q ∈ Y, dist q b ≤ D)
    (h : IsApproxSaddlePointOn X Y (regularizedPayoff f (ε / (2 * D ^ 2)) (ε / (2 * D ^ 2)) a b) (ε / 2) x y) :
    IsApproxSaddlePointOn X Y f ε x y := by
  refine ⟨h.1, h.2.1, fun p hp q hq => ?_⟩
  let ν := ε / (2 * D ^ 2)
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hb₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hX p hp) 2) hν
  have hb₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hY q hq) 2) hν
  have hc : ν * D ^ 2 = ε / 2 := by dsimp [ν]; field_simp
  have hh := regularization_gap h p hp q hq
  change f x q - f p y ≤ ε / 2 +
      ν * (dist p a ^ 2 - dist x a ^ 2) / 2 + ν * (dist q b ^ 2 - dist y b ^ 2) / 2 at hh
  linarith only [hh, hb₁, hb₂, hc, mul_nonneg hν (sq_nonneg (dist x a)), mul_nonneg hν (sq_nonneg (dist y b))]

/-- **Lemma 37, approximate and weighted.** The weighted squared distance of an approximate
regularized saddle to the centers is at most that of any original saddle plus `2ε`. -/
theorem regularization_radius {νx νy ε : ℝ} {a x p : M} {b y q : N}
    (hf : IsSaddlePointOn X Y f p q)
    (h : IsApproxSaddlePointOn X Y (regularizedPayoff f νx νy a b) ε x y) :
    νx * dist x a ^ 2 + νy * dist y b ^ 2 ≤ νx * dist p a ^ 2 + νy * dist q b ^ 2 + 2 * ε := by
  have hd := regularization_gap h p hf.1 q hf.2.1
  have hq := (hf.2.2.2 y h.2.1).trans (hf.2.2.1 x h.1)
  linarith only [hd, hq]

/-- The equal-weight specialization of the approximate radius bound. -/
theorem regularization_common_radius {ν ε : ℝ} (hν : 0 < ν) {z u p : GProd M N}
    (hf : IsSaddlePointOn X Y f p.fst p.snd)
    (h : IsApproxSaddlePointOn X Y (regularizedPayoff f ν ν z.fst z.snd) ε u.fst u.snd) :
    dist u z ^ 2 ≤ dist p z ^ 2 + 2 * ε / ν := by
  have hh := regularization_radius hf h
  rw [prod_dist_sq, prod_dist_sq]
  apply le_of_mul_le_mul_left _ hν
  have he : ν * (2 * ε / ν) = 2 * ε := by field_simp
  linarith only [hh, he]

/-- The printed shifts of Algorithm 2 do not guarantee the weak-coupling bound. -/
theorem ramma_printed_shift_counterexample : (
    let μ : ℝ := 1 / 100
    let Lxy : ℝ := 1
    let ξ : ℝ := 1
    let shift := 9 * ξ * μ + max Lxy μ
    (μ + shift) * (μ + shift) < 4 * Lxy ^ 2) := by norm_num

/-- Using `2Lxy` rather than `Lxy` in both maxima gives the required decoupling. Each
corrected shift is at most twice the printed one. -/
theorem ramma_corrected_shift {ξ μx μy Lxy : ℝ} (hξ : 0 ≤ ξ)
    (hx : 0 < μx) (hy : 0 < μy) (hL : 0 ≤ Lxy) : (
    let νx := 9 * ξ * μx + max (2 * Lxy) μx
    let νy := 9 * ξ * μy + max (2 * Lxy) μy
    0 < νx ∧ 0 < νy ∧ 4 * Lxy ^ 2 ≤ (μx + νx) * (μy + νy) ∧
      νx ≤ 2 * (9 * ξ * μx + max Lxy μx) ∧ νy ≤ 2 * (9 * ξ * μy + max Lxy μy)) := by
  intro νx νy
  have ht (μ : ℝ) (hμ : 0 < μ) :
      let ν := 9 * ξ * μ + max (2 * Lxy) μ
      0 < ν ∧ 2 * Lxy ≤ μ + ν ∧ ν ≤ 2 * (9 * ξ * μ + max Lxy μ) := by
    intro ν
    have hb : 0 ≤ 9 * ξ * μ := by positivity
    have hm : max (2 * Lxy) μ ≤ 2 * max Lxy μ :=
      max_le (mul_le_mul_of_nonneg_left (le_max_left Lxy μ) (by norm_num))
        (by linarith only [le_max_right Lxy μ, hμ])
    exact ⟨by linarith only [le_max_right (2 * Lxy) μ, hb, hμ],
      by linarith only [le_max_left (2 * Lxy) μ, hb, hμ], by linarith only [hm, hb]⟩
  obtain ⟨hx', hxl, hxu⟩ := ht μx hx
  obtain ⟨hy', hyl, hyu⟩ := ht μy hy
  refine ⟨hx', hy', ?_, hxu, hyu⟩
  have he := mul_le_mul hxl hyl (show 0 ≤ 2 * Lxy by positivity) (show 0 ≤ μx + νx by positivity)
  nlinarith only [he]

variable {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T]

/-- Moduli for a minimizing slice (also applied to the negative transposed payoff for the
maximizing slice). A possibly negative initial modulus is allowed. -/
theorem regularization_min_slice {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hκ : κmax ≤ 0) {νx νy μ L R : ℝ} (hν : 0 ≤ νx)
    {g : ∀ x, T x} {a : M} {b y : N} (hR : ∀ u ∈ X, dist u a ≤ R)
    (hc : StronglyGConvexOn X (fun u => f u y) g μ) (hs : GSmoothOn X (fun u => f u y) g L) :
    StronglyGConvexOn X (fun u => regularizedPayoff f νx νy a b u y) (fun u => g u - νx • logMap u a) (μ + νx) ∧
      GSmoothOn X (fun u => regularizedPayoff f νx νy a b u y) (fun u => g u - νx • logMap u a)
        (L + νx * zeta κmin R) := by
  have hp := (hL.stronglyGConvexOn_sqDist_of_nonpos hκ a X).smul hν
  have hq : GSmoothOn X (fun u => dist u a ^ 2 / 2) (fun u => -logMap u a) (zeta κmin R) :=
    fun u hu v hv => hU.gSmoothOn_sqDist a R u (Metric.mem_closedBall.mpr (hR u hu))
      v (Metric.mem_closedBall.mpr (hR v hv))
  have hstrong := hc.add hp
  have hsmooth := hs.add (hq.smul hν)
  constructor <;> intro u hu v hv
  · have hh := hstrong u hu v hv
    simp only [smul_neg, ← sub_eq_add_neg, mul_one] at hh
    dsimp only [regularizedPayoff]
    linarith only [hh]
  · have hh := hsmooth u hu v hv
    simp only [smul_neg, ← sub_eq_add_neg] at hh
    dsimp only [regularizedPayoff]
    linarith only [hh]

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- The first-order bounds for the maximizing slice, written for its negative. -/
theorem regularization_max_slice {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {κmin κmax : ℝ} (hU : CosineUpper N κmin)
    (hL : CosineLower N κmax) (hκ : κmax ≤ 0) {νx νy μ L R : ℝ} (hν : 0 ≤ νy)
    {g : ∀ y, S y} {a x : M} {b : N} (hR : ∀ v ∈ Y, dist v b ≤ R)
    (hc : StronglyGConvexOn Y (fun v => -f x v) (fun v => -g v) μ)
    (hs : GSmoothOn Y (fun v => -f x v) (fun v => -g v) L) :
    StronglyGConvexOn Y (fun v => -regularizedPayoff f νx νy a b x v) (fun v => -g v - νy • logMap v b) (μ + νy) ∧
      GSmoothOn Y (fun v => -regularizedPayoff f νx νy a b x v) (fun v => -g v - νy • logMap v b)
        (L + νy * zeta κmin R) := by
  have he : (fun v => -regularizedPayoff f νx νy a b x v) =
      (fun v => regularizedPayoff (fun v u => -f u v) νy νx b a v x) := by
    funext v
    unfold regularizedPayoff
    ring
  rw [he]
  exact regularization_min_slice hU hL hκ hν hR hc hs

omit [MetricSpace N] in
/-- Adding the own-coordinate quadratic does not affect a cross partial difference. -/
theorem regularization_cross_difference {g : ∀ x, N → T x} {ν : ℝ} {a x : M} {y z : N} :
    (g x y - ν • logMap x a) - (g x z - ν • logMap x a) = g x y - g x z := by abel

end Lemmata.RiemannianMinMax
