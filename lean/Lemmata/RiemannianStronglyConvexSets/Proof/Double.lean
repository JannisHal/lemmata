module

public import Lemmata.RiemannianStronglyConvexSets.Proof.FrankWolfe

@[expose] public section

/-!
# The double exponential map and the approximate scaling inequality

For a double geodesically strongly convex set, the optimality of a maximizer `v` of
`⟪w, log_x ·⟫`, tested against the point `exp_{γ(t)}(Γ ζ)` with `ζ` in the direction of `w`,
gives an exact inequality for every `t ∈ [0, 1)` with the residual of the exponential map
operator. If the residual vanishes this is the scaling inequality with the full modulus `α`; if it
grows at most cubically, letting `t → 1` gives the scaling inequality up to the factor
`1 - C d(x, v)²`, and the Frank–Wolfe steps contract by `max (1/2) (1 - (1 - η) α c / (2 L))`
once `C d(x_t, v_t)² ≤ η`.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian Filter
open scoped RealInnerProductSpace Topology

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]

/-- The point `exp_x(t log_x v)` is the point of the geodesic at `t`. -/
theorem expMap_smul_logMap (x v : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    expMap x (t • logMap x v) = geodesic x v t :=
  logMap_injective x (by rw [logMap_expMap, logMap_geodesic x v ht])

/-- **The exact inequality of a double geodesically strongly convex set** (Proposition 6.3 for
every `t`). If `v ∈ C` maximizes `⟪w, log_x ·⟫` on `C`, `x ∈ C` and `t ∈ [0, 1]`, then with
`ρ = α t (1 - t) d(x, v)²`,
`ρ ‖w‖ + ⟪w, R_x(t log_x v, (ρ / ‖w‖) w)⟫ ≤ (1 - t) ⟪w, log_x v⟫`. -/
theorem double_scaling {d : M → M → ℝ} {C : Set M} {α : ℝ}
    (hC : DoubleGeodesicStronglyConvex d C α) (hα : 0 ≤ α) {x : M} (hx : x ∈ C) (w : T x)
    {v : M} (hv : v ∈ C) (hmax : ∀ z ∈ C, ⟪w, logMap x z⟫ ≤ ⟪w, logMap x v⟫) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    α * (t * (1 - t)) * d x v ^ 2 * ‖w‖ +
        ⟪w, residual x (t • logMap x v) ((α * (t * (1 - t)) * d x v ^ 2 / ‖w‖) • w)⟫ ≤
      (1 - t) * ⟪w, logMap x v⟫ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set ρ := α * (t * (1 - t)) * d x v ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg (mul_nonneg hα (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)))
    (sq_nonneg _)
  set ζ := (ρ / ‖w‖) • w with hζ
  have hζn : ‖ζ‖ = ρ := by
    rw [hζ, norm_smul, Real.norm_of_nonneg (div_nonneg hρ0 hn.le), div_mul_cancel₀ _ hn.ne']
  set m := geodesic x v t with hm
  have hz : ‖transport x m ζ‖ ≤ α * (t * (1 - t)) * d x v ^ 2 := by
    rw [LinearIsometry.norm_map, hζn]
  obtain ⟨c, hc, hlc⟩ := hC x hx v hv t ht _ hz
  have hce : c = doubleExp x (t • logMap x v) ζ := by
    rw [doubleExp, expMap_smul_logMap x v ht, ← hlc, expMap_logMap]
  have hlog : logMap x c = t • logMap x v + ζ + residual x (t • logMap x v) ζ := by
    rw [hce, residual]; abel
  have hopt := hmax c hc
  rw [hlog, inner_add_right, inner_add_right, real_inner_smul_right, hζ, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hopt
  have e : ρ / ‖w‖ * ‖w‖ ^ 2 = ρ * ‖w‖ := by field_simp
  rw [e, ← hζ] at hopt
  linarith

/-- **The approximate scaling inequality with the constants of the proof** (Proposition 6.3,
corrected). A double geodesically `α`-strongly convex set satisfies the approximate scaling
inequality with the modulus `α / 2`, for a symmetric `d`, with the residual
`2 R_x((1/2) log_x v, (α d(x, v)² / (4 ‖w‖)) w)`. -/
theorem double_approx {d : M → M → ℝ} (hsymm : ∀ a b, d a b = d b a) {C : Set M} {α : ℝ}
    (hC : DoubleGeodesicStronglyConvex d C α) (hα : 0 ≤ α) :
    ApproxScalingInequality d C (α / 2) (fun x w v =>
      (2 : ℝ) • residual x ((1 / 2 : ℝ) • logMap x v) ((α / 4 * d x v ^ 2 / ‖w‖) • w)) := by
  intro x hx w v hv hmax
  have h := double_scaling hC hα hx w hv hmax (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : α * (1 / 2 * (1 - 1 / 2)) * d x v ^ 2 = α / 4 * d x v ^ 2 := by ring
  rw [e] at h
  rw [real_inner_smul_right, hsymm v x]
  linarith

/-- The growth condition of Theorem 7.2, `‖R_x(u, w)‖ ≤ C max(‖u‖² ‖w‖, ‖w‖² ‖u‖)` for all
tangent vectors at the points of `C`, implies the cubic growth at the vectors that occur. -/
theorem residualGrowth_of_max {d : M → M → ℝ} {C : Set M} {α Cr : ℝ} (hCr : 0 ≤ Cr)
    (h : ∀ x ∈ C, ∀ u w : T x, ‖residual x u w‖ ≤ Cr * max (‖u‖ ^ 2 * ‖w‖) (‖w‖ ^ 2 * ‖u‖)) :
    ResidualGrowth d C α Cr := by
  intro x hx v _ t _ ζ _
  have h1 := h x hx (t • logMap x v) ζ
  have h2 : max (‖t • logMap x v‖ ^ 2 * ‖ζ‖) (‖ζ‖ ^ 2 * ‖t • logMap x v‖) ≤
      ‖t • logMap x v‖ ^ 2 * ‖ζ‖ + ‖t • logMap x v‖ * ‖ζ‖ ^ 2 := by
    apply max_le
    · nlinarith [mul_nonneg (norm_nonneg (t • logMap x v)) (sq_nonneg ‖ζ‖)]
    · nlinarith [mul_nonneg (sq_nonneg ‖t • logMap x v‖) (norm_nonneg ζ)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hCr]

/-- **A flat exponential map operator gives the scaling inequality with the full modulus**
(Proposition A.1, with `α` in place of `α / 2`). If the residual of the exponential map
operator vanishes at the points of `C`, a double geodesically `α`-strongly convex set with
respect to the distance of the space satisfies the Riemannian scaling inequality with `α`. -/
theorem flat_scaling {C : Set M} {α : ℝ} (hC : DoubleGeodesicStronglyConvex dist C α)
    (hα : 0 ≤ α) (hflat : ∀ x ∈ C, ∀ u w : T x, residual x u w = 0) : ScalingInequality C α := by
  intro x hx w v hv hmax
  have hB : 0 ≤ ⟪w, logMap x v⟫ := by have := hmax x hx; rwa [logMap_self, inner_zero_right] at this
  rw [norm_logMap]
  apply le_of_forall_lt_one hB
  intro t ht0 ht1
  have h := double_scaling hC hα hx w hv hmax ⟨ht0, ht1.le⟩
  rw [hflat x hx, inner_zero_right, add_zero] at h
  have h1t : 0 < 1 - t := by linarith
  have key : (1 - t) * (t * (α * ‖w‖ * dist x v ^ 2)) ≤ (1 - t) * ⟪w, logMap x v⟫ := by
    nlinarith
  exact le_of_mul_le_mul_left key h1t

/-- **The approximate scaling inequality in the limit `t → 1`** (Proposition 6.3, repaired). For
a double geodesically `α`-strongly convex set whose residual grows cubically with the constant
`C`, `⟪w, log_x v⟫ ≥ α ‖w‖ d(x, v)² (1 - C ‖log_x v‖²)` for every maximizer `v` of
`⟪w, log_x ·⟫` on `C`. -/
theorem double_scaling_limit {d : M → M → ℝ} {C : Set M} {α Cr : ℝ}
    (hC : DoubleGeodesicStronglyConvex d C α) (hα : 0 ≤ α) (hgrowth : ResidualGrowth d C α Cr) {x : M} (hx : x ∈ C) (w : T x) {v : M} (hv : v ∈ C)
    (hmax : ∀ z ∈ C, ⟪w, logMap x z⟫ ≤ ⟪w, logMap x v⟫) :
    α * ‖w‖ * d x v ^ 2 * (1 - Cr * ‖logMap x v‖ ^ 2) ≤ ⟪w, logMap x v⟫ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set A := ⟪w, logMap x v⟫
  set W := ‖w‖
  set ℓ := ‖logMap x v‖
  set D := d x v
  let g : ℝ → ℝ := fun t => α * t * W * D ^ 2 - W * Cr * α * t ^ 3 * ℓ ^ 2 * D ^ 2 -
    W * Cr * α ^ 2 * t ^ 3 * (1 - t) * ℓ * D ^ 4
  have hg1 : g 1 = α * W * D ^ 2 * (1 - Cr * ℓ ^ 2) := by simp only [g]; ring
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 → g t ≤ A := by
    intro t ht0 ht1
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
    have h1t : 0 < 1 - t := by linarith
    have h := double_scaling hC hα hx w hv hmax ht
    set ρ := α * (t * (1 - t)) * D ^ 2 with hρ
    have hρ0 : 0 ≤ ρ := mul_nonneg (mul_nonneg hα (mul_nonneg ht0 h1t.le)) (sq_nonneg _)
    have hζn : ‖(ρ / W) • w‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ0 hn.le), div_mul_cancel₀ _ hn.ne']
    have hR := hgrowth x hx v hv t ht _ hζn.le
    rw [hζn, norm_smul, Real.norm_of_nonneg ht0] at hR
    have hRw : -(W * (Cr * (t * ℓ) ^ 2 * ρ + Cr * (t * ℓ) * ρ ^ 2)) ≤
        ⟪w, residual x (t • logMap x v) ((ρ / W) • w)⟫ := by
      have := neg_abs_le ⟪w, residual x (t • logMap x v) ((ρ / W) • w)⟫
      have h2 := abs_real_inner_le_norm w (residual x (t • logMap x v) ((ρ / W) • w))
      nlinarith [mul_le_mul_of_nonneg_left hR hn.le]
    have h3 : (1 - t) * g t ≤ (1 - t) * A := by
      have e : (1 - t) * g t = ρ * W - W * (Cr * (t * ℓ) ^ 2 * ρ + Cr * (t * ℓ) * ρ ^ 2) := by
        simp only [g, hρ]; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left h3 h1t
  have hcont : Continuous g := by fun_prop
  have hlim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
    (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), g t ≤ A := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact key t ht.1.le ht.2
  rw [← hg1]
  exact le_of_tendsto hlim hev

/-- **Linear convergence of Frank–Wolfe on double geodesically strongly convex sets**
(Theorem 7.2, repaired). If `C` is geodesically convex and double geodesically `α`-strongly
convex with respect to the distance of the space, its residual grows cubically with the constant
`C_R`, `f` is convex and `L`-smooth on `C`, `‖grad‖ ≥ c` on `C`, and the step satisfies
`C_R d(x, v)² ≤ η ≤ 1`, then `f(x') - f(x*) ≤ max (1/2) (1 - (1 - η) α c / (2 L)) (f(x) - f(x*))`.
No bound on the gradient is needed. -/
theorem rfw_double_step {C : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L α c Cr η : ℝ}
    (hC : GConvexSet C) (hf : GConvexOn C f grad) (hs : GSmoothOn C f grad L) (hL : 0 < L)
    (hα : 0 ≤ α) (hc : 0 ≤ c) (hgrad : ∀ x ∈ C, c ≤ ‖grad x‖)
    (hdouble : DoubleGeodesicStronglyConvex dist C α) (hgrowth : ResidualGrowth dist C α Cr)
    {xstar : M} (hxstar : xstar ∈ C) (hmin : ∀ y ∈ C, f xstar ≤ f y) {x v x' : M} (hx : x ∈ C)
    (hstep : IsRFWStep C grad L x v x') (hη : Cr * dist x v ^ 2 ≤ η) (hη1 : η ≤ 1) :
    f x' - f xstar ≤ max (1 / 2) (1 - (1 - η) * α * c / (2 * L)) * (f x - f xstar) := by
  have hβ : 0 ≤ (1 - η) * α * c := mul_nonneg (mul_nonneg (by linarith) hα) hc
  refine rfw_step_of_gap hC hf hs hL hβ hxstar hmin hx hstep ?_
  obtain ⟨hv, hlmo, -⟩ := hstep
  have h1 := double_scaling_limit hdouble hα hgrowth hx (-grad x) hv (fun z hz => by
    rw [inner_neg_left, inner_neg_left, neg_le_neg_iff]; exact hlmo z hz)
  rw [norm_neg, norm_logMap, inner_neg_left] at h1
  have h2 : (1 - η) * α * c * dist x v ^ 2 ≤
      α * ‖grad x‖ * dist x v ^ 2 * (1 - Cr * dist x v ^ 2) := by
    have h3 : 1 - η ≤ 1 - Cr * dist x v ^ 2 := by linarith
    have h4 : 0 ≤ 1 - η := by linarith
    have h5 : α * c * dist x v ^ 2 ≤ α * ‖grad x‖ * dist x v ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrad x hx) hα) (sq_nonneg _)
    nlinarith [mul_le_mul h3 h5 (by positivity) (by linarith), mul_nonneg hα hc]
  linarith

/-- **Linear convergence of Frank–Wolfe on double geodesically strongly convex sets**
(Theorem 7.2, repaired, for a run): if every step satisfies `C_R d(x_n, v_n)² ≤ η ≤ 1`, then
`f(x_n) - f(x*) ≤ max (1/2) (1 - (1 - η) α c / (2 L))ⁿ (f(x_0) - f(x*))`. -/
theorem rfw_double_linear {C : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L α c Cr η : ℝ}
    (hC : GConvexSet C) (hf : GConvexOn C f grad) (hs : GSmoothOn C f grad L) (hL : 0 < L)
    (hα : 0 ≤ α) (hc : 0 ≤ c) (hgrad : ∀ x ∈ C, c ≤ ‖grad x‖)
    (hdouble : DoubleGeodesicStronglyConvex dist C α) (hgrowth : ResidualGrowth dist C α Cr)
    {xstar : M} (hxstar : xstar ∈ C) (hmin : ∀ y ∈ C, f xstar ≤ f y) (hη1 : η ≤ 1) {x : ℕ → M}
    (hx0 : x 0 ∈ C)
    (hrun : ∀ n, ∃ v, IsRFWStep C grad L (x n) v (x (n + 1)) ∧ Cr * dist (x n) v ^ 2 ≤ η)
    (n : ℕ) :
    x n ∈ C ∧ f (x n) - f xstar ≤
      max (1 / 2) (1 - (1 - η) * α * c / (2 * L)) ^ n * (f (x 0) - f xstar) := by
  induction n with
  | zero => simp [hx0]
  | succ n ih =>
    obtain ⟨v, hv, hη⟩ := hrun n
    have hmem : x (n + 1) ∈ C := by
      obtain ⟨hvC, -, s, hs01, he, -⟩ := hv
      rw [he]; exact hC _ ih.1 v hvC s hs01
    refine ⟨hmem, ?_⟩
    have h1 := rfw_double_step hC hf hs hL hα hc hgrad hdouble hgrowth hxstar hmin ih.1 hv hη hη1
    have hq : 0 ≤ max (1 / 2) (1 - (1 - η) * α * c / (2 * L)) := le_max_of_le_left (by norm_num)
    calc f (x (n + 1)) - f xstar
        ≤ max (1 / 2) (1 - (1 - η) * α * c / (2 * L)) * (f (x n) - f xstar) := h1
      _ ≤ max (1 / 2) (1 - (1 - η) * α * c / (2 * L)) *
          (max (1 / 2) (1 - (1 - η) * α * c / (2 * L)) ^ n * (f (x 0) - f xstar)) :=
          mul_le_mul_of_nonneg_left ih.2 hq
      _ = max (1 / 2) (1 - (1 - η) * α * c / (2 * L)) ^ (n + 1) * (f (x 0) - f xstar) := by
          ring

end Lemmata.RiemannianStronglyConvexSets
