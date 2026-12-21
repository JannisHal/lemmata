module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Uniform
public import Lemmata.RiemannianGD.Main

@[expose] public section

/-!
# Theorem 34 for every curvature bound

The weakly convex proximal point method samples, with probability at least `2/3`, an iterate at
which the Moreau envelope has a gradient of norm at most `ε`. In positive curvature the
proximal problems are strongly convex if `γ⁻¹ δ_D > ρ` for the diameter `D` of the set; the
gradient exists when, in addition, the logarithm is continuous on the set.
-/

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration Lemmata.RiemannianGD MeasureTheory
open scoped ENNReal

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **The proximal problem of a weakly convex function in every curvature.** If `D` bounds the
distances from `c` to the points of geodesics of `X`, with `D √κ < π` if `κ > 0`, the proximal
objective at `c` is strongly convex along geodesics with the modulus `γ⁻¹ δ_D - ρ`. -/
theorem weak_prox_modulus_curved {κ : ℝ} (hL : CosineLower M κ) {X : Set M} (hX : GConvexSet X)
    {f : M → ℝ} {γ ρ D : ℝ} (hγ : 0 < γ) (hf : StronglyGeodesicallyConvexOn X f (-ρ)) {c : M}
    (hD : ∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist c (geodesic a b t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) :
    StronglyGeodesicallyConvexOn X (proxValue f γ c) (γ⁻¹ * delta κ D - ρ) := by
  have hsq := (hL.stronglyGConvexOn_sqDist c hD hπ).stronglyGeodesicallyConvexOn hX
  intro a ha b hb t ht
  have h1 := hf a ha b hb t ht
  have h2 := mul_le_mul_of_nonneg_left (hsq a ha b hb t ht) (inv_nonneg.mpr hγ.le)
  have e (s : ℝ) : s / (2 * γ) = γ⁻¹ * (s / 2) := by ring
  change f (geodesic a b t) + dist (geodesic a b t) c ^ 2 / (2 * γ) ≤
    (1 - t) * (f a + dist a c ^ 2 / (2 * γ)) + t * (f b + dist b c ^ 2 / (2 * γ)) -
      (γ⁻¹ * delta κ D - ρ) / 2 * (t * (1 - t)) * dist a b ^ 2
  simp only [e]
  nlinarith [h1, h2]

private theorem residual_step_of_modulus {X : Set M} (hX : GConvexSet X) {f : M → ℝ}
    {γ ν σ : ℝ} (hγ : 0 < γ) (hν : 0 < ν) {x q y : M} (hx : x ∈ X)
    (hmod : StronglyGeodesicallyConvexOn X (proxValue f γ x) ν)
    (h : IsAbsoluteProx X f γ σ x q y) :
    dist x q ^ 2 ≤ 4 * γ * (f x - f y) + 4 * γ * σ + 4 * σ / ν := by
  have hmin := h.1.le hx
  change proxValue f γ x q ≤ proxValue f γ x x at hmin
  have hstep := h.2.2.trans (add_le_add_left hmin σ)
  change f y + dist y x ^ 2 / (2 * γ) ≤ f x + dist x x ^ 2 / (2 * γ) + σ at hstep
  rw [dist_self, zero_pow two_ne_zero, zero_div, add_zero, dist_comm y x] at hstep
  have hd : dist x y ^ 2 ≤ 2 * γ * (f x - f y + σ) := by
    rw [mul_comm (2 * γ), ← div_le_iff₀ (by positivity : 0 < 2 * γ)]
    linarith only [hstep]
  have hsc := hmod.add_le_of_isMinOn hX h.1.1 h.1.2 h.2.1
  have hq : dist y q ^ 2 ≤ 2 * σ / ν := by
    rw [dist_comm q y] at hsc
    rw [le_div_iff₀ hν]
    linarith only [hsc, h.2.2]
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle x y q) 2
  calc
    dist x q ^ 2 ≤ 2 * dist x y ^ 2 + 2 * dist y q ^ 2 := by
      nlinarith only [ht, sq_nonneg (dist x y - dist y q)]
    _ ≤ 2 * (2 * γ * (f x - f y + σ)) + 2 * (2 * σ / ν) :=
      add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
        (mul_le_mul_of_nonneg_left hq (by norm_num))
    _ = _ := by ring

/-- The residual sum of an inexact proximal run, for any common modulus `ν > 0` of the proximal
problems at the points of `X`. -/
theorem residual_sum_of_modulus {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {γ ν σ : ℝ}
    (hγ : 0 < γ) (hν : 0 < ν) (hmod : ∀ c ∈ X, StronglyGeodesicallyConvexOn X (proxValue f γ c) ν)
    {N : ℕ} {x q : ℕ → M} (hx₀ : x 0 ∈ X)
    (hrun : ∀ k < N, IsAbsoluteProx X f γ σ (x k) (q k) (x (k + 1))) :
    (∑ k ∈ Finset.range N, dist (x k) (q k) ^ 2) ≤
      4 * γ * (f (x 0) - f (x N)) + (N : ℝ) * (4 * γ * σ + 4 * σ / ν) := by
  have hmem (k : ℕ) (hk : k ≤ N) : x k ∈ X := by
    cases k with
    | zero => exact hx₀
    | succ k => exact (hrun k (Nat.lt_of_succ_le hk)).2.1
  have h (n : ℕ) (hn : n ≤ N) :
      (∑ k ∈ Finset.range n, dist (x k) (q k) ^ 2) ≤
        4 * γ * (f (x 0) - f (x n)) + (n : ℝ) * (4 * γ * σ + 4 * σ / ν) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' := Nat.lt_of_succ_le hn
      have hs := residual_step_of_modulus hX hγ hν (hmem n hn'.le)
        (hmod _ (hmem n hn'.le)) (hrun n hn')
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih hn'.le, hs]
  exact h N le_rfl

/-- The finite count of large residuals, for any common modulus `ν > 0`. -/
theorem stationarity_budget_of_modulus {X : Set M} (hX : GConvexSet X) {f : M → ℝ}
    {γ ν σ ε lower : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hε : 0 < ε)
    (hmod : ∀ c ∈ X, StronglyGeodesicallyConvexOn X (proxValue f γ c) ν)
    (hfloor : ∀ a ∈ X, lower ≤ f a) {N : ℕ} {x q : ℕ → M} (hx₀ : x 0 ∈ X)
    (hrun : ∀ k < N, IsAbsoluteProx X f γ σ (x k) (q k) (x (k + 1)))
    (hN : 24 * (f (x 0) - lower) ≤ γ * (N : ℝ) * ε ^ 2)
    (hσ : 24 * σ * (γ + ν⁻¹) ≤ (γ * ε) ^ 2) :
    3 * ((Finset.range N).filter (fun k => γ * ε < dist (x k) (q k))).card ≤ N := by
  have hmem : x N ∈ X := by
    cases N with
    | zero => exact hx₀
    | succ k => exact (hrun k (Nat.lt_succ_self _)).2.1
  have hs := residual_sum_of_modulus hX hγ hν hmod hx₀ hrun
  have hfirst := mul_le_mul_of_nonneg_left hN hγ.le
  have hsecond := mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg N)
  have hfN := mul_le_mul_of_nonneg_left (hfloor _ hmem) (show 0 ≤ 4 * γ by positivity)
  apply weak_prox_stationarity_count hγ hε x q
  simp only [div_eq_mul_inv] at hs
  nlinarith only [hs, hfirst, hsecond, hfN]

private theorem uniform_two_thirds {n : ℕ} (hn : 0 < n) {bad : ℕ → Prop} [DecidablePred bad]
    (hc : 3 * ((Finset.range n).filter bad).card ≤ n) {S : Set ℕ}
    (hs : ∀ i < n, ¬bad i → i ∈ S) : (
    let P := Measure.uniformOfFinset (Finset.range n)
    IsProbabilityMeasure P ∧ 2/3 ≤ P S) := by
  classical
  intro P
  have hn' : (n : ℝ≥0∞) ≠ 0 := by positivity
  constructor
  · rw [isProbabilityMeasure_iff,Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self hn' (ENNReal.natCast_ne_top n)]
  rw [Measure.uniformOfFinset_apply,Finset.card_range]
  have he := Finset.card_filter_add_card_filter_not (s := Finset.range n) bad
  rw [Finset.card_range] at he
  have hh : ((Finset.range n).filter (fun k => ¬bad k)).card ≤
      ((Finset.range n).filter (· ∈ S)).card :=
    Finset.card_le_card (fun i hi => by
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨h₁,hs i (Finset.mem_range.mp h₁) h₂⟩)
  have h : 2*n ≤ ((Finset.range n).filter (· ∈ S)).card * 3 := by omega
  rw [ENNReal.le_div_iff_mul_le (.inl hn') (.inl (ENNReal.natCast_ne_top _)),
    div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv,ENNReal.div_le_iff (by norm_num) (by norm_num)]
  exact_mod_cast h

/-- **Theorem 34 for every curvature bound.** Let the two cosine inequalities hold for
`κmin`, `κmax`, let `X` be compact and geodesically convex with diameter at most `D`, and let
`r > 0` with `(D + r) √κmax < π` if `κmax > 0`. Let `f` be `ρ`-weakly convex and lower
semicontinuous on `X`, `γ > 0` with `ν = γ⁻¹ δ_D - ρ > 0`, and let the logarithm at each point
of `X` be continuous on `X`. For a run of `n ≥ 1` steps whose proximal values are within `σ`
of every feasible comparator, if `24 (f(x₀) - lower) ≤ γ n ε²` and
`24 σ (γ + ν⁻¹) ≤ (γ ε)²`, a uniformly random index `k < n` gives, with probability at least
`2/3`, a point `x_k ∈ X` at which the Moreau envelope has a first-order vector of norm at most
`ε`. -/
theorem prox_sample_curved {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    {X : Set M} (hXc : IsCompact X) (hX : GConvexSet X) {D r : ℝ}
    (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ D) (hr : 0 < r)
    (hπ : 0 < κmax → (D + r) * √κmax < Real.pi) {f : M → ℝ} {γ ρ σ ε lower : ℝ}
    (hγ : 0 < γ) (hν : 0 < γ⁻¹ * delta κmax D - ρ) (hε : 0 < ε)
    (hf : StronglyGeodesicallyConvexOn X f (-ρ)) (hl : LowerSemicontinuousOn f X)
    (hlog : ∀ a ∈ X, ContinuousOn (logMap a) X) (hfloor : ∀ y ∈ X, lower ≤ f y)
    {n : ℕ} (hn : 0 < n) {x : ℕ → M} (hx : x 0 ∈ X)
    (hrun : ∀ k < n, x (k + 1) ∈ X ∧
      ∀ y ∈ X, proxValue f γ (x k) (x (k + 1)) ≤ proxValue f γ (x k) y + σ)
    (hN : 24 * (f (x 0) - lower) ≤ γ * n * ε ^ 2)
    (hσ : 24 * σ * (γ + (γ⁻¹ * delta κmax D - ρ)⁻¹) ≤ (γ * ε) ^ 2) : (
    let P := Measure.uniformOfFinset (Finset.range n)
    let m := moreauEnvelope X f γ
    IsProbabilityMeasure P ∧ 2/3 ≤ P {k | k < n ∧ x k ∈ X ∧
      ∃ g : T (x k), Ramma.LogGradient m (x k) g ∧ ‖g‖ ≤ ε}) := by
  classical
  have hne : X.Nonempty := ⟨_, hx⟩
  choose p hp using fun k => proximal_exists hXc hne hl γ (x k)
  have hm (k : ℕ) (hk : k ≤ n) : x k ∈ X := by
    cases k with
    | zero => exact hx
    | succ k => exact (hrun _ (Nat.lt_of_succ_le hk)).1
  have hπD : 0 < κmax → D * √κmax < Real.pi := fun hκ => by
    have := hπ hκ
    nlinarith [Real.sqrt_nonneg κmax]
  have hgeo (c : M) (hc : c ∈ X) :
      ∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist c (geodesic a b t) ≤ D :=
    fun a ha b hb t ht => hdiam c hc _ (hX a ha b hb t ht)
  have hmod : ∀ c ∈ X, StronglyGeodesicallyConvexOn X (proxValue f γ c)
      (γ⁻¹ * delta κmax D - ρ) := fun c hc =>
    weak_prox_modulus_curved hL hX hγ hf (hgeo c hc) hπD
  have hcount := stationarity_budget_of_modulus hX hγ hν hε hmod hfloor hx
    (fun k hk => ⟨hp k, (hrun k hk).1, (hrun k hk).2 _ (hp k).1⟩) hN hσ
  rw [← weak_prox_count_log_norm hγ] at hcount
  refine uniform_two_thirds hn hcount (fun k hk hgood => ?_)
  have hmem := hm k hk.le
  refine ⟨hk, hmem, _, ?_, le_of_not_gt hgood⟩
  exact moreau_gradient_curved_aux hU hL hXc hl hγ (hp k)
    (fun q hq => prox_unique_aux hL hX hγ hf (hgeo _ hmem) hπD hν (hp k) hq)
    (fun a ha => hdiam a ha _ hmem) hr hπ ((hlog _ hmem).continuousWithinAt (hp k).1)

end Lemmata.RiemannianMinMax
