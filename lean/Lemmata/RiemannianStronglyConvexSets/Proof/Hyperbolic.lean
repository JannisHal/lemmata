module

public import Lemmata.RiemannianStronglyConvexSets.Defs

@[expose] public section

/-!
# Theorem 9.1 in hyperbolic space

The linear minimization oracle over a closed ball of hyperbolic space reduces to the plane
spanned by `log_x x₀` and `v`, as on the sphere. Along the geodesic from `x` in a unit
direction `p` the hyperbolic law of cosines gives `cosh d = a cosh α - b sinh α` with
`a = cosh d(x, x₀)` and `b = (sinh d(x, x₀) / d(x, x₀)) ⟪p, log_x x₀⟫`, and the exit time from
the ball of radius `r` is `log ((c + √(c² + b² - a²)) / (a - b))` with `c = cosh r`.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian Lemmata.ConstantCurvature
open scoped RealInnerProductSpace

section PlaneReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Reflection into a plane.** For `e ≠ 0`, a vector `v` that is not a multiple of `e`, and any
`ℓ`, there is `ℓ'` in the span of `e` and `v` with the norm of `ℓ`, the inner product of `ℓ` with
`e`, and `⟪v, ℓ'⟫ ≤ ⟪v, ℓ⟫`. -/
theorem plane_reflect {e v : E} (he : e ≠ 0) (hnd : ∀ c : ℝ, v ≠ c • e) (ℓ : E) :
    ∃ ℓ' ∈ Submodule.span ℝ {e, v}, ‖ℓ'‖ = ‖ℓ‖ ∧ ⟪ℓ', e⟫ = ⟪ℓ, e⟫ ∧ ⟪v, ℓ'⟫ ≤ ⟪v, ℓ⟫ := by
  set P := Submodule.span ℝ {e, v} with hP
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  have heP : e ∈ P := Submodule.subset_span (by simp)
  have hen0 : 0 < ‖e‖ := norm_pos_iff.mpr he
  obtain ⟨ê, hê⟩ : ∃ ê : E, ê = (1 / ‖e‖) • e := ⟨_, rfl⟩
  have hêê : ⟪ê, ê⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hê, norm_smul, Real.norm_of_nonneg (by positivity),
      one_div_mul_cancel hen0.ne', one_pow]
  have hê1 : ‖ê‖ = 1 := by
    rw [hê, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hen0.ne']
  have heê : e = ‖e‖ • ê := by
    rw [hê, smul_smul, mul_one_div_cancel hen0.ne', one_smul]
  obtain ⟨u, hu⟩ : ∃ u : E, u = v - ⟪v, ê⟫ • ê := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by
    intro h
    apply hnd (⟪v, ê⟫ / ‖e‖)
    have h1 : v = ⟪v, ê⟫ • ê := by rw [← sub_eq_zero, ← hu, h]
    calc v = ⟪v, ê⟫ • ê := h1
      _ = ⟪v, ê⟫ • ((1 / ‖e‖) • e) := by rw [hê]
      _ = (⟪v, ê⟫ / ‖e‖) • e := by rw [smul_smul]; ring_nf
  have hun0 : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  obtain ⟨n, hn⟩ : ∃ n : E, n = (1 / ‖u‖) • u := ⟨_, rfl⟩
  have hnn : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, norm_smul, Real.norm_of_nonneg (by positivity),
      one_div_mul_cancel hun0.ne', one_pow]
  have hn1 : ‖n‖ = 1 := by
    rw [hn, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hun0.ne']
  have hun : u = ‖u‖ • n := by
    rw [hn, smul_smul, mul_one_div_cancel hun0.ne', one_smul]
  have hên : ⟪ê, n⟫ = 0 := by
    have h1 : ⟪ê, u⟫ = 0 := by
      rw [hu, inner_sub_right, real_inner_smul_right, hêê, real_inner_comm]
      ring
    rw [hun, real_inner_smul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left hun0.ne'
  have hnê : ⟪n, ê⟫ = 0 := by rw [real_inner_comm]; exact hên
  have hv' : v = ⟪v, ê⟫ • ê + ‖u‖ • n := by rw [← hun, hu]; abel
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = ⟪ℓ, ê⟫ := ⟨_, rfl⟩
  have hα₁ρ : α₁ ^ 2 ≤ ‖ℓ‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm ℓ ê
    rw [hê1, mul_one, ← hα₁] at h1
    rw [← sq_abs α₁]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = √(‖ℓ‖ ^ 2 - α₁ ^ 2) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβ ▸ Real.sqrt_nonneg _
  have hβ2 : β ^ 2 = ‖ℓ‖ ^ 2 - α₁ ^ 2 := by rw [hβ]; exact Real.sq_sqrt (by linarith)
  refine ⟨α₁ • ê - β • n, ?_, ?_, ?_, ?_⟩
  · have hê' : ê ∈ P := by rw [hê]; exact P.smul_mem _ heP
    have hn' : n ∈ P := by
      rw [hn, hu]; exact P.smul_mem _ (P.sub_mem hvP (P.smul_mem _ hê'))
    exact P.sub_mem (P.smul_mem _ hê') (P.smul_mem _ hn')
  · have h1 : ‖α₁ • ê - β • n‖ ^ 2 = ‖ℓ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        hêê, hnn, hên, hnê]
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  · rw [heê, real_inner_smul_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hêê, hnê, ← hα₁]
    ring
  · have hnℓ : -β ≤ ⟪n, ℓ⟫ := by
      have e1 : ⟪n, ℓ⟫ = ⟪n, ℓ - α₁ • ê⟫ := by
        rw [inner_sub_right, real_inner_smul_right, hnê, mul_zero, sub_zero]
      have e2 : ‖ℓ - α₁ • ê‖ ^ 2 = β ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
          ← hα₁, hβ2, hê1]
        ring
      have e3 : ‖ℓ - α₁ • ê‖ = β := (pow_left_inj₀ (norm_nonneg _) hβ0 two_ne_zero).mp e2
      have h3 := neg_abs_le ⟪n, ℓ - α₁ • ê⟫
      have h4 := abs_real_inner_le_norm n (ℓ - α₁ • ê)
      rw [hn1, one_mul, e3] at h4
      linarith
    have e4 : ⟪v, α₁ • ê - β • n⟫ = ⟪v, ê⟫ * α₁ - ‖u‖ * β := by
      conv_lhs => rw [hv']
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hêê, hên, hnê, hnn]
      ring
    have e5 : ⟪v, ℓ⟫ = ⟪v, ê⟫ * α₁ + ‖u‖ * ⟪n, ℓ⟫ := by
      conv_lhs => rw [hv']
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm ℓ ê, ← hα₁]
    rw [e4, e5]
    nlinarith [mul_le_mul_of_nonneg_left hnℓ hun0.le]

end PlaneReflection

section Hyperbolic

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The hyperbolic law of cosines along a geodesic from `x`, for `ℓ` in the tangent space. -/
theorem cosh_dist_expMap (x x₀ : Hyperbolic W) (ℓ : W) :
    Real.cosh (dist (expMap x ℓ) x₀) = Real.cosh ‖ℓ‖ * Real.cosh (dist x x₀) -
      Real.sinh ‖ℓ‖ / ‖ℓ‖ * (Real.sinh (dist x x₀) / dist x x₀) * ⟪ℓ, logMap x x₀⟫ := by
  have h := Hyperbolic.cosh_dist_eq x (expMap x ℓ) x₀
  rw [Hyperbolic.expMap_eq, Hyperbolic.dist_expPt, Hyperbolic.logVec_expPt] at h
  rw [Hyperbolic.expMap_eq, h]
  rfl

/-- Along a unit direction: `cosh d(exp_x(α p), x₀) = a cosh α - b sinh α` for `α ≥ 0`. -/
theorem cosh_dist_ray (x x₀ : Hyperbolic W) {p : W} (hp : ‖p‖ = 1) {α : ℝ} (hα : 0 ≤ α) :
    Real.cosh (dist (expMap x (α • p)) x₀) = Real.cosh α * Real.cosh (dist x x₀) -
      Real.sinh α * (Real.sinh (dist x x₀) / dist x x₀ * ⟪p, logMap x x₀⟫) := by
  rw [cosh_dist_expMap, norm_smul, hp, mul_one, Real.norm_of_nonneg hα, real_inner_smul_left]
  rcases hα.eq_or_lt with h0 | hpos
  · subst h0; simp
  · field_simp

/-- The slope `b` is less than `a = cosh d(x, x₀)` in absolute value. -/
theorem abs_slope_lt (x x₀ : Hyperbolic W) {p : W} (hp : ‖p‖ = 1) :
    |Real.sinh (dist x x₀) / dist x x₀ * ⟪p, logMap x x₀⟫| < Real.cosh (dist x x₀) := by
  have h1 : |⟪p, logMap x x₀⟫| ≤ dist x x₀ := by
    have := abs_real_inner_le_norm p (logMap x x₀)
    rwa [hp, one_mul, norm_logMap] at this
  have h2 : 0 ≤ Real.sinh (dist x x₀) / dist x x₀ := by
    have := Real.sinh_nonneg_iff.mpr (dist_nonneg (x := x) (y := x₀))
    positivity
  have h3 : |Real.sinh (dist x x₀) / dist x x₀ * ⟪p, logMap x x₀⟫| ≤ Real.sinh (dist x x₀) := by
    rw [abs_mul, abs_of_nonneg h2]
    calc Real.sinh (dist x x₀) / dist x x₀ * |⟪p, logMap x x₀⟫|
        ≤ Real.sinh (dist x x₀) / dist x x₀ * dist x x₀ := mul_le_mul_of_nonneg_left h1 h2
      _ = Real.sinh (dist x x₀) := Lemmata.ConstantCurvature.sinh_div_mul_self _
  exact h3.trans_lt (Real.sinh_lt_cosh _)

theorem cosh_le_iff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : Real.cosh s ≤ Real.cosh t ↔ s ≤ t := by
  rw [Real.cosh_le_cosh, abs_of_nonneg hs, abs_of_nonneg ht]

theorem cosh_inj {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Real.cosh s = Real.cosh t) : s = t :=
  le_antisymm ((cosh_le_iff hs ht).mp h.le) ((cosh_le_iff ht hs).mp h.ge)

/-- **The exit time from a ball of hyperbolic space** (Proposition 9.3 in hyperbolic space).
Let `d(x, x₀) ≤ r` and let `p` be a unit vector. Then the exit time `α*` is nonnegative,
`exp_x(α* p)` is at distance `r` from `x₀`, the points `exp_x(α p)` with `0 ≤ α ≤ α*` lie in
the ball and those with `α > α*` do not. -/
theorem hyp_exit_time (x x₀ : Hyperbolic W) {p : W} (hp : ‖p‖ = 1) {r : ℝ}
    (hx : dist x x₀ ≤ r) :
    0 ≤ hypExitTime x x₀ p r ∧ dist (expMap x (hypExitTime x x₀ p r • p)) x₀ = r ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (hypExitTime x x₀ p r), dist (expMap x (α • p)) x₀ ≤ r) ∧
      ∀ α, hypExitTime x x₀ p r < α → r < dist (expMap x (α • p)) x₀ := by
  set a := Real.cosh (dist x x₀) with ha
  set b := Real.sinh (dist x x₀) / dist x x₀ * ⟪p, logMap x x₀⟫ with hb
  set c := Real.cosh r with hc
  have hr0 : 0 ≤ r := dist_nonneg.trans hx
  have hab := abs_slope_lt x x₀ hp
  rw [← ha, ← hb] at hab
  have hD : 0 < a - b := by linarith [le_abs_self b]
  have hac : a ≤ c := (cosh_le_iff dist_nonneg hr0).mpr hx
  have ha1 : 1 ≤ a := Real.one_le_cosh _
  have hdisc : 0 ≤ c ^ 2 + b ^ 2 - a ^ 2 := by nlinarith [sq_nonneg b]
  set sq := √(c ^ 2 + b ^ 2 - a ^ 2) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsq2 : sq ^ 2 = c ^ 2 + b ^ 2 - a ^ 2 := Real.sq_sqrt hdisc
  have hsqb : -b ≤ sq := by
    have : b ^ 2 ≤ sq ^ 2 := by rw [hsq2]; nlinarith
    have := abs_le_of_sq_le_sq' this hsq0
    linarith [this.1]
  set uplus := (c + sq) / (a - b) with huplus
  have hu1 : 1 ≤ uplus := by rw [huplus, le_div_iff₀ hD]; linarith
  have hupos : 0 < uplus := by linarith
  have hT : hypExitTime x x₀ p r = Real.log uplus := rfl
  -- the value along the ray in terms of `u = exp α`
  have hcd : c - (a - b) ≤ sq := by
    rcases le_or_gt (c - (a - b)) 0 with h | h
    · linarith
    · have h2 : (c - (a - b)) ^ 2 ≤ sq ^ 2 := by rw [hsq2]; nlinarith
      exact (pow_le_pow_iff_left₀ h.le hsq0 two_ne_zero).mp h2
  have hval : ∀ α, 0 ≤ α → 2 * Real.exp α * (Real.cosh (dist (expMap x (α • p)) x₀) - c) =
      (((a - b) * Real.exp α - c) ^ 2 - sq ^ 2) / (a - b) := by
    intro α hα
    rw [cosh_dist_ray x x₀ hp hα, ← ha, ← hb, Real.cosh_eq, Real.sinh_eq, hsq2,
      eq_div_iff hD.ne', Real.exp_neg]
    have he := Real.exp_pos α
    field_simp
    ring
  have hlow : ∀ α, 0 ≤ α → -sq ≤ (a - b) * Real.exp α - c := by
    intro α hα
    have := Real.one_le_exp hα
    nlinarith
  have hpos_e : ∀ α, 0 < 2 * Real.exp α := fun α => by positivity
  refine ⟨Real.log_nonneg hu1, ?_, ?_, ?_⟩
  · -- at the exit time
    have hα0 : 0 ≤ Real.log uplus := Real.log_nonneg hu1
    have h := hval _ hα0
    rw [Real.exp_log hupos, huplus, mul_div_cancel₀ _ hD.ne', add_sub_cancel_left, sub_self,
      zero_div] at h
    have hcosh : Real.cosh (dist (expMap x (Real.log uplus • p)) x₀) = c := by
      have h2 : (2 : ℝ) * ((c + sq) / (a - b)) ≠ 0 := by
        have := hupos
        rw [huplus] at this
        positivity
      have := (mul_eq_zero.mp h).resolve_left h2
      linarith
    rw [hT]
    exact cosh_inj dist_nonneg hr0 hcosh
  · intro α hα
    have h := hval α hα.1
    have hle : Real.exp α ≤ uplus := by
      rw [← Real.exp_log hupos]; exact Real.exp_le_exp.mpr (hT ▸ hα.2)
    have h1 : (a - b) * Real.exp α - c ≤ sq := by
      have := mul_le_mul_of_nonneg_left hle hD.le
      rw [huplus, mul_div_cancel₀ _ hD.ne'] at this
      linarith
    have h2 : ((a - b) * Real.exp α - c) ^ 2 ≤ sq ^ 2 := by
      have := hlow α hα.1
      nlinarith
    have h3 : Real.cosh (dist (expMap x (α • p)) x₀) ≤ c := by
      have h4 : (((a - b) * Real.exp α - c) ^ 2 - sq ^ 2) / (a - b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
      rw [← h] at h4
      have := (hpos_e α)
      nlinarith
    exact (cosh_le_iff dist_nonneg hr0).mp h3
  · intro α hα
    have hα0 : 0 ≤ α := le_trans (Real.log_nonneg hu1) (hT ▸ hα.le)
    have h := hval α hα0
    have hgt : uplus < Real.exp α := by
      rw [← Real.exp_log hupos]; exact Real.exp_lt_exp.mpr (hT ▸ hα)
    have h1 : sq < (a - b) * Real.exp α - c := by
      have := mul_lt_mul_of_pos_left hgt hD
      rw [huplus, mul_div_cancel₀ _ hD.ne'] at this
      linarith
    have h2 : sq ^ 2 < ((a - b) * Real.exp α - c) ^ 2 := by nlinarith
    have h3 : c < Real.cosh (dist (expMap x (α • p)) x₀) := by
      have h4 : 0 < (((a - b) * Real.exp α - c) ^ 2 - sq ^ 2) / (a - b) :=
        div_pos (by linarith) hD
      rw [← h] at h4
      have := (hpos_e α)
      nlinarith
    by_contra hle
    rw [not_lt] at hle
    exact absurd ((cosh_le_iff dist_nonneg hr0).mpr hle) (not_le.mpr h3)

/-- Pushing a point of the ball outward along its direction, as on the sphere: a point
`exp_x ℓ'` of the ball with `ℓ'` in a subspace `P` containing `v` and `⟪v, ℓ'⟫ ≤ m` gives a unit
direction `p ∈ P` with `α*(p) ⟪v, p⟫ ≤ m`. -/
theorem hyp_lmo_final (x x₀ : Hyperbolic W) {r : ℝ} (hx : dist x x₀ ≤ r) {v : W} (hv : v ≠ 0)
    (P : Submodule ℝ W) (hvP : v ∈ P) (ℓ' : W) (hℓP : ℓ' ∈ P)
    (hin : dist (expMap x ℓ') x₀ ≤ r) {m : ℝ} (hm : ⟪v, ℓ'⟫ ≤ m) :
    ∃ p : W, ‖p‖ = 1 ∧ p ∈ P ∧ hypExitTime x x₀ p r * ⟪v, p⟫ ≤ m := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rcases lt_or_ge ⟪v, ℓ'⟫ 0 with hneg | hnn
  · have hρ : 0 < ‖ℓ'‖ := by
      rcases (norm_nonneg ℓ').lt_or_eq with h | h
      · exact h
      · rw [eq_comm, norm_eq_zero] at h
        rw [h, inner_zero_right] at hneg
        exact absurd hneg (lt_irrefl 0)
    set p := (1 / ‖ℓ'‖) • ℓ' with hp
    have hpn : ‖p‖ = 1 := by
      rw [hp, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hρ.ne']
    refine ⟨p, hpn, P.smul_mem _ hℓP, ?_⟩
    obtain ⟨h0, -, -, hout⟩ := hyp_exit_time x x₀ hpn hx
    have hlp : ‖ℓ'‖ • p = ℓ' := by rw [hp, smul_smul, mul_one_div_cancel hρ.ne', one_smul]
    have hge : ‖ℓ'‖ ≤ hypExitTime x x₀ p r := by
      by_contra hlt
      rw [not_le] at hlt
      have := hout ‖ℓ'‖ hlt
      rw [hlp] at this
      linarith
    have hvp : ⟪v, p⟫ < 0 := by
      rw [hp, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (by positivity) hneg
    have e : ‖ℓ'‖ * ⟪v, p⟫ = ⟪v, ℓ'⟫ := by
      rw [← real_inner_smul_right, hlp]
    nlinarith
  · set p := -((1 / ‖v‖) • v) with hp
    have hpn : ‖p‖ = 1 := by
      rw [hp, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hvn.ne']
    refine ⟨p, hpn, P.neg_mem (P.smul_mem _ hvP), ?_⟩
    obtain ⟨h0, -⟩ := hyp_exit_time x x₀ hpn hx
    have hvp : ⟪v, p⟫ = -‖v‖ := by
      rw [hp, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [hvp]
    nlinarith

/-- Two tangent vectors at `x` with the same norm and the same inner product with `log_x x₀`
give points at the same distance from `x₀`. -/
theorem dist_expMap_eq (x x₀ : Hyperbolic W) {ℓ ℓ' : W} (hn : ‖ℓ'‖ = ‖ℓ‖)
    (hi : ⟪ℓ', logMap x x₀⟫ = ⟪ℓ, logMap x x₀⟫) :
    dist (expMap x ℓ') x₀ = dist (expMap x ℓ) x₀ := by
  apply cosh_inj dist_nonneg dist_nonneg
  rw [cosh_dist_expMap, cosh_dist_expMap, hn, hi]

/-- The component of `log_x z` along `log_x x₀` for `z` in the ball of radius `r` around `x₀`:
`⟪log_x z, log_x x₀⟫ ≥ -(r - d(x, x₀)) d(x, x₀)`. -/
theorem hyp_axis_component (x x₀ z : Hyperbolic W) {r : ℝ} (hx : dist x x₀ ≤ r)
    (hz : dist z x₀ ≤ r) :
    -((r - dist x x₀) * dist x x₀) ≤ ⟪logMap x z, logMap x x₀⟫ := by
  have h := (Hyperbolic.cosineLower (V := W)).of_nonpos (by norm_num) x z x₀
  have hCS : -(dist x z * dist x x₀) ≤ ⟪logMap x z, logMap x x₀⟫ := by
    have := neg_abs_le ⟪logMap x z, logMap x x₀⟫
    have h2 := abs_real_inner_le_norm (logMap x z) (logMap x x₀)
    rw [norm_logMap, norm_logMap] at h2
    linarith
  rcases le_or_gt (r - dist x x₀) (dist x z) with hs | hs
  · have hz2 : dist z x₀ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hz 2
    have hs2 : (r - dist x x₀) ^ 2 ≤ dist x z ^ 2 :=
      pow_le_pow_left₀ (by linarith) hs 2
    nlinarith
  · nlinarith [dist_nonneg (x := x) (y := x₀)]

/-- The point at signed distance `t` from `x` towards `x₀` on the geodesic through `x` and `x₀`
is at distance `|d(x, x₀) - t|` from `x₀`. -/
theorem dist_axis (x x₀ : Hyperbolic W) (hx0 : 0 < dist x x₀) (t : ℝ) :
    dist (expMap x ((t / dist x x₀) • logMap x x₀)) x₀ = |dist x x₀ - t| := by
  apply cosh_inj dist_nonneg (abs_nonneg _)
  have hn : ‖(t / dist x x₀) • logMap x x₀‖ = |t| := by
    rw [norm_smul, norm_logMap, Real.norm_eq_abs, abs_div, abs_of_pos hx0,
      div_mul_cancel₀ _ hx0.ne']
  rw [cosh_dist_expMap, hn, Real.cosh_abs, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_logMap, Real.cosh_abs, Real.cosh_sub]
  have hst : Real.sinh |t| / |t| * t = Real.sinh t := by
    rcases lt_trichotomy t 0 with htn | h0 | htp
    · rw [abs_of_neg htn, Real.sinh_neg]
      have : t ≠ 0 := htn.ne
      field_simp
    · simp [h0]
    · rw [abs_of_pos htp]
      have : t ≠ 0 := htp.ne'
      field_simp
  have e : Real.sinh |t| / |t| * (Real.sinh (dist x x₀) / dist x x₀) *
      (t / dist x x₀ * dist x x₀ ^ 2) =
      (Real.sinh |t| / |t| * t) * (Real.sinh (dist x x₀) / dist x x₀ * dist x x₀) := by
    field_simp
  rw [e, hst, Lemmata.ConstantCurvature.sinh_div_mul_self]
  ring

/-- **Theorem 9.1 and Proposition 9.2 in hyperbolic space.** For `x` in the closed ball of radius
`r` around `x₀` and a tangent vector `v ≠ 0` at `x`, for every point `z` of the ball there is a
unit vector `p` in the span of `log_x x₀` and `v` with `α*(p) ⟪v, p⟫ ≤ ⟪v, log_x z⟫`; the point
`exp_x(α*(p) p)` lies on the boundary sphere of the ball. -/
theorem hyp_lmo (x x₀ : Hyperbolic W) {r : ℝ} (hx : dist x x₀ ≤ r) {v : W} (hv : v ≠ 0)
    (z : Hyperbolic W) (hz : dist z x₀ ≤ r) :
    ∃ p : W, ‖p‖ = 1 ∧ p ∈ Submodule.span ℝ {logMap x x₀, v} ∧
      hypExitTime x x₀ p r * ⟪v, p⟫ ≤ ⟪v, logMap x z⟫ := by
  set P := Submodule.span ℝ {logMap x x₀, v} with hP
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  have heP : logMap x x₀ ∈ P := Submodule.subset_span (by simp)
  have hzx : expMap x (logMap x z) = z := expMap_logMap x z
  by_cases hxx : x = x₀
  · -- at the center
    subst hxx
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set ℓ' := -((‖logMap x z‖ / ‖v‖) • v) with hℓ'
    have hℓ'n : ‖ℓ'‖ = ‖logMap x z‖ := by
      rw [hℓ', norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hvn.ne']
    refine hyp_lmo_final x x hx hv P hvP ℓ' (P.neg_mem (P.smul_mem _ hvP)) ?_ ?_
    · rw [dist_comm, dist_expMap, hℓ'n, norm_logMap]
      rw [dist_comm] at hz
      exact hz
    · rw [hℓ', inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have e : ‖logMap x z‖ / ‖v‖ * ‖v‖ ^ 2 = ‖v‖ * ‖logMap x z‖ := by field_simp
      rw [e]
      have := neg_abs_le ⟪v, logMap x z⟫
      have h2 := abs_real_inner_le_norm v (logMap x z)
      linarith
  have hd0 : 0 < dist x x₀ := dist_pos.mpr hxx
  have he0 : logMap x x₀ ≠ 0 := by
    intro h
    have := norm_logMap x x₀
    rw [h, norm_zero] at this
    linarith
  by_cases hnd : ∀ c : ℝ, v ≠ c • logMap x x₀
  · -- the generic case: reflect into the plane
    obtain ⟨ℓ', hℓ'P, hn, hi, hobj⟩ := plane_reflect he0 hnd (logMap x z)
    refine hyp_lmo_final x x₀ hx hv P hvP ℓ' (by rwa [hP]) ?_ hobj
    rw [dist_expMap_eq x x₀ hn hi, hzx]
    exact hz
  · -- the degenerate case: `v` is a multiple of `log_x x₀`
    simp only [not_forall, not_not] at hnd
    obtain ⟨c, hc⟩ := hnd
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv (by rw [hc, zero_smul])
    have hee : ⟪logMap x x₀, logMap x x₀⟫ = dist x x₀ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_logMap]
    have haxis : ∀ t : ℝ, |dist x x₀ - t| ≤ r →
        (t / dist x x₀) • logMap x x₀ ∈ P ∧
        dist (expMap x ((t / dist x x₀) • logMap x x₀)) x₀ ≤ r ∧
        ⟪v, (t / dist x x₀) • logMap x x₀⟫ = c * t * dist x x₀ := by
      intro t ht
      refine ⟨P.smul_mem _ heP, by rw [dist_axis x x₀ hd0]; exact ht, ?_⟩
      rw [hc, real_inner_smul_left, real_inner_smul_right, hee]
      field_simp
    have hzx' : dist x z ≤ dist x x₀ + r := by
      linarith [dist_triangle x x₀ z, dist_comm x₀ z]
    rcases lt_or_gt_of_ne hc0 with hcn | hcp
    · have ht : |dist x x₀ - (dist x x₀ + r)| ≤ r := by
        rw [show dist x x₀ - (dist x x₀ + r) = -r by ring, abs_neg,
          abs_of_nonneg (dist_nonneg.trans hx)]
      obtain ⟨h1, h2, h3⟩ := haxis (dist x x₀ + r) ht
      refine hyp_lmo_final x x₀ hx hv P hvP _ h1 h2 ?_
      rw [h3, hc, real_inner_smul_left]
      have hCS : ⟪logMap x x₀, logMap x z⟫ ≤ dist x x₀ * (dist x x₀ + r) := by
        have := real_inner_le_norm (logMap x x₀) (logMap x z)
        rw [norm_logMap, norm_logMap] at this
        exact this.trans (mul_le_mul_of_nonneg_left hzx' hd0.le)
      nlinarith
    · have ht : |dist x x₀ - -(r - dist x x₀)| ≤ r := by
        rw [show dist x x₀ - -(r - dist x x₀) = r by ring, abs_of_nonneg (dist_nonneg.trans hx)]
      obtain ⟨h1, h2, h3⟩ := haxis (-(r - dist x x₀)) ht
      refine hyp_lmo_final x x₀ hx hv P hvP _ h1 h2 ?_
      rw [h3, hc, real_inner_smul_left]
      have hax := hyp_axis_component x x₀ z hx hz
      rw [real_inner_comm] at hax
      nlinarith

end Hyperbolic

end Lemmata.RiemannianStronglyConvexSets
