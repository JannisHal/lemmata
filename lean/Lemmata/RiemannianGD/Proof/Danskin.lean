module

public import Lemmata.RiemannianGD.Proof.Moreau
public import Lemmata.RiemannianGD.Proof.Compact

@[expose] public section

/-!
# Danskin's theorem and the gradient of the Moreau envelope in every curvature

A version of Danskin's theorem in logarithmic coordinates: the value function of a family with
a unique maximizer, uniform first-order expansions and derivatives continuous at the maximizer
has the derivative of the maximizing member. Applied to the proximal problem it gives the
gradient of the Moreau envelope when the proximal point is unique and the logarithm is
continuous, in every curvature. A one-dimensional example shows that the printed version of
Danskin's theorem, without these hypotheses, is false.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian Filter Topology
open scoped RealInnerProductSpace

section Danskin

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- Near-maximizers of a function with a unique maximizer on a compact set lie near the
maximizer: for an open set `U` around the maximizer there is a gap `c > 0` such that every
point of `Y` with value above `φ - c` lies in `U`. -/
theorem exists_gap_of_unique {N : Type*} [TopologicalSpace N] {Y : Set N} (hY : IsCompact Y)
    {g : N → ℝ} {ys : N} {m : ℝ} (hg : ∀ y ∈ Y, g y ≤ m) (huniq : ∀ y ∈ Y, g y = m → y = ys)
    (husc : UpperSemicontinuousOn g Y) {U : Set N} (hU : IsOpen U) (hys : ys ∈ U) :
    ∃ c > 0, ∀ y ∈ Y, m - c < g y → y ∈ U := by
  by_cases hK : (Y \ U).Nonempty
  · obtain ⟨k, hk, hmax⟩ := (husc.mono Set.sdiff_subset).exists_isMaxOn hK (hY.diff hU)
    have hlt : g k < m := by
      rcases (hg k hk.1).lt_or_eq with h | h
      · exact h
      · exact absurd (huniq k hk.1 h ▸ hys) hk.2
    refine ⟨m - g k, by linarith, fun y hy hgy => ?_⟩
    by_contra hyU
    have := hmax ⟨hy, hyU⟩
    simp only [Set.mem_ofPred_eq] at this
    linarith
  · refine ⟨1, one_pos, fun y hy _ => ?_⟩
    by_contra hyU
    exact hK ⟨y, hy, hyU⟩

/-- **Proposition 31, Danskin's theorem, in the form that holds.** Let `φ` be the maximum over a
compact set `Y` of a family `h x'`, attained near `x`, with the unique maximizer `y*` at `x`, and
let `h x` be upper semicontinuous on `Y`. Let the members have first-order expansions at `x`,
uniformly in `y ∈ Y`, with vectors `G y` that are bounded on `Y` and continuous at `y*`. Then
`φ` has the first-order expansion at `x` with the vector `G y*`. -/
theorem danskin_aux {N : Type*} [TopologicalSpace N] {Y : Set N} (hY : IsCompact Y)
    {h : M → N → ℝ} {φ : M → ℝ} {x : M} {ys : N} (hys : ys ∈ Y)
    (hφ : ∀ x', ∀ y ∈ Y, h x' y ≤ φ x') (hatt : ∀ᶠ x' in 𝓝 x, ∃ y ∈ Y, φ x' = h x' y)
    (hφx : φ x = h x ys) (huniq : ∀ y ∈ Y, h x y = φ x → y = ys)
    (husc : UpperSemicontinuousOn (h x) Y) {G : N → T x} {K : ℝ} (hK : ∀ y ∈ Y, ‖G y‖ ≤ K)
    (hGc : ContinuousWithinAt G Y ys)
    (hexp : ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y ∈ Y,
      |h x' y - h x y - ⟪G y, logMap x x'⟫| ≤ ε * dist x x') :
    Tendsto (fun x' => (φ x' - φ x - ⟪G ys, logMap x x'⟫) / dist x x') (𝓝 x) (𝓝 0) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK ys hys)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / 3 with hε'
  have hε'0 : 0 < ε' := by positivity
  -- the vectors near `G y*`
  obtain ⟨U, hUo, hysU, hUG⟩ : ∃ U : Set N, IsOpen U ∧ ys ∈ U ∧
      ∀ y ∈ U ∩ Y, ‖G y - G ys‖ < ε' := by
    have hmem : G ⁻¹' Metric.ball (G ys) ε' ∈ 𝓝[Y] ys :=
      hGc.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hε'0)
    obtain ⟨U, hUo, hysU, hsub⟩ := mem_nhdsWithin.mp hmem
    exact ⟨U, hUo, hysU, fun y hy => by
      have := hsub hy
      simpa [Metric.mem_ball, dist_eq_norm] using this⟩
  obtain ⟨c, hc, hgap⟩ := exists_gap_of_unique hY (fun y hy => hφx ▸ hφ x y hy)
    (fun y hy hyv => huniq y hy (hφx ▸ hyv)) husc hUo hysU
  -- uniform closeness of the members near `x`
  have hclose : ∀ᶠ x' in 𝓝 x, ∀ y ∈ Y, |h x' y - h x y| ≤ c / 3 := by
    have hball : ∀ᶠ x' in 𝓝 x, dist x x' < c / (3 * (K + 1)) := by
      have := Metric.ball_mem_nhds x (by positivity : 0 < c / (3 * (K + 1)))
      filter_upwards [this] with x' hx'
      rw [Metric.mem_ball, dist_comm] at hx'
      exact hx'
    filter_upwards [hexp 1 one_pos, hball] with x' h1 hb y hy
    have hi : |⟪G y, logMap x x'⟫| ≤ K * dist x x' := by
      have := abs_real_inner_le_norm (G y) (logMap x x')
      rw [norm_logMap] at this
      exact this.trans (mul_le_mul_of_nonneg_right (hK y hy) dist_nonneg)
    have h2 := h1 y hy
    have hd : (K + 1) * dist x x' ≤ c / 3 := by
      rw [lt_div_iff₀ (by positivity)] at hb
      nlinarith
    calc |h x' y - h x y| ≤ |h x' y - h x y - ⟪G y, logMap x x'⟫| + |⟪G y, logMap x x'⟫| := by
          have := abs_add_le (h x' y - h x y - ⟪G y, logMap x x'⟫) ⟪G y, logMap x x'⟫
          simpa using this
      _ ≤ 1 * dist x x' + K * dist x x' := add_le_add h2 hi
      _ ≤ c / 3 := by linarith
  filter_upwards [hatt, hclose, hexp ε' hε'0] with x' hx'att hx'cl hx'exp
  obtain ⟨y', hy', hφy'⟩ := hx'att
  rw [Real.dist_eq, sub_zero]
  rcases eq_or_ne x x' with hxx | hxx
  · subst hxx
    simp [hε]
  have hd : 0 < dist x x' := dist_pos.mpr hxx
  -- the maximizer at `x'` is near `y*`
  have hy'U : y' ∈ U := by
    apply hgap y' hy'
    have h1 := hx'cl y' hy'
    have h2 := hx'cl ys hys
    have h3 := hφ x' ys hys
    rw [abs_le] at h1 h2
    rw [← hφx]
    linarith
  have hG := hUG y' ⟨hy'U, hy'⟩
  have hin : |⟪G y' - G ys, logMap x x'⟫| ≤ ε' * dist x x' := by
    have := abs_real_inner_le_norm (G y' - G ys) (logMap x x')
    rw [norm_logMap] at this
    exact this.trans (mul_le_mul_of_nonneg_right hG.le dist_nonneg)
  have hup := hx'exp y' hy'
  have hlo := hx'exp ys hys
  have hφxy' := hφ x y' hy'
  have hφx'ys := hφ x' ys hys
  rw [abs_le] at hup hlo hin
  rw [inner_sub_left] at hin
  rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd, abs_lt]
  constructor <;> nlinarith

/-- **The printed Proposition 31 is false.** For `h(x, y) = -y + 2 min(|x|, y)` on
`ℝ × [0, 1]`, which is continuous, the maximizer of `h(0, ·)` is `y = 0` and unique, and
`h(·, 0) = 0` is differentiable with derivative `0`. But the maximum of `h(t, ·)` over `[0, 1]`
is `t` for `t ∈ [0, 1]`, attained at `y = t`. So the value function has the directional
derivative `1` in the direction `1` and is not differentiable at `0`, while the printed
proposition gives the directional derivative `0` and the gradient `0`. -/
theorem danskin_printed_fails_aux :
    Continuous (fun p : ℝ × ℝ => danskinExample p.1 p.2) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1,
      danskinExample 0 y ≤ danskinExample 0 0 ∧ (danskinExample 0 y = danskinExample 0 0 → y = 0)) ∧
    (∀ x, danskinExample x 0 = 0) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ y ∈ Set.Icc (0 : ℝ) 1, danskinExample t y ≤ t) ∧
      danskinExample t t = t := by
  refine ⟨by unfold danskinExample; fun_prop, fun y hy => ?_, fun x => ?_, fun t ht => ?_⟩
  · simp only [danskinExample, abs_zero]
    have h1 : min (0 : ℝ) y = 0 := min_eq_left hy.1
    rw [h1, min_self]
    constructor
    · linarith [hy.1]
    · intro h; linarith
  · simp only [danskinExample]
    rw [min_eq_right (abs_nonneg x)]
    ring
  · refine ⟨fun y hy => ?_, ?_⟩
    · simp only [danskinExample, abs_of_nonneg ht.1]
      rcases le_total t y with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · simp only [danskinExample, abs_of_nonneg ht.1, min_self]
      ring

end Danskin

section Moreau

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- The negative of a lower semicontinuous function is upper semicontinuous. -/
theorem upperSemicontinuousOn_neg {X : Set M} {g : M → ℝ} (hg : LowerSemicontinuousOn g X) :
    UpperSemicontinuousOn (fun y => -g y) X := by
  intro a ha b hb
  have := hg a ha (-b) (by linarith)
  filter_upwards [this] with z hz
  linarith

/-- **The first-order expansion of the squared distance**, uniformly in the far point. Under
the two cosine inequalities, for `d(x, y) ≤ D`, `d(x, x') ≤ r` and `(D + r) √κmax < π`, the
difference `d(y, x)² - d(y, x')² - 2 ⟪log_x y, log_x x'⟫` is at most
`(ζ_D + |δ_{D+r}|) d(x, x')²` in absolute value. -/
theorem sq_dist_expansion {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    {D r : ℝ} (hπ : 0 < κmax → (D + r) * √κmax < Real.pi) {x x' y : M}
    (hy : dist y x ≤ D) (hx' : dist x x' ≤ r) :
    |dist y x ^ 2 - dist y x' ^ 2 - 2 * ⟪logMap x y, logMap x x'⟫| ≤
      (zeta κmin D + |delta κmax (D + r)|) * dist x x' ^ 2 := by
  have hup := hU.le_of_le x x' y (D := D) (by rw [dist_comm]; exact hy)
  have hlo := hL x x' y (D + r) (fun t ht => by
    calc dist y (geodesic x x' t) ≤ dist y x + dist x (geodesic x x' t) := dist_triangle _ _ _
      _ ≤ D + r := by
        rw [dist_left_geodesic x x' ht]
        nlinarith [ht.1, ht.2, dist_nonneg (x := x) (y := x')]) hπ
  have hc := real_inner_comm (logMap x x') (logMap x y)
  have hz : 0 ≤ zeta κmin D := (zeta_pos κmin (dist_nonneg.trans hy)).le
  have hab := neg_abs_le (delta κmax (D + r))
  rw [dist_comm x y, dist_comm x' y] at hup hlo
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (dist x x'), abs_nonneg (delta κmax (D + r)),
    le_abs_self (delta κmax (D + r))]

/-- **Lemma 10 in every curvature.** Let the two cosine inequalities hold, let `X` be compact and
`f` lower semicontinuous on `X`, and let `p` be the unique proximal point of `x` for `f` on `X`
with the parameter `η > 0`. Let `d(a, x) ≤ D` for `a ∈ X`, let `r > 0` with
`(D + r) √κmax < π` if `κmax > 0`, and let the logarithm at `x` be continuous at `p` within
`X`. Then the Moreau envelope has the first-order expansion at `x` with the vector
`-η⁻¹ log_x p`. -/
theorem moreau_gradient_curved_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) {X : Set M} (hXc : IsCompact X) {f : M → ℝ}
    (hl : LowerSemicontinuousOn f X) {η D r : ℝ} (hη : 0 < η) {x p : M}
    (hp : IsProximalPoint X f η x p) (huniq : ∀ q, IsProximalPoint X f η x q → q = p)
    (hD : ∀ a ∈ X, dist a x ≤ D) (hr : 0 < r)
    (hπ : 0 < κmax → (D + r) * √κmax < Real.pi)
    (hlog : ContinuousWithinAt (logMap x) X p) :
    Tendsto (fun y => (moreauEnvelope X f η y - moreauEnvelope X f η x -
      ⟪-(η⁻¹ • logMap x p), logMap x y⟫) / dist x y) (𝓝 x) (𝓝 0) := by
  have hne : X.Nonempty := ⟨p, hp.1⟩
  have hprox : ∀ z, ∃ q, IsProximalPoint X f η z q := fun z => proximal_exists hXc hne hl η z
  set h : M → M → ℝ := fun z y => -(f y + dist y z ^ 2 / (2 * η)) with hh
  set φ : M → ℝ := fun z => -moreauEnvelope X f η z with hφdef
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD p hp.1)
  have key := danskin_aux (T := T) (x := x) (ys := p) (h := h) (φ := φ) (Y := X) hXc hp.1
    (G := fun y => η⁻¹ • logMap x y) (K := D / η)
    (fun z y hy => by
      obtain ⟨q, hq⟩ := hprox z
      have := moreauEnvelope_le hq hy
      simp only [hh, hφdef]
      linarith)
    (Eventually.of_forall fun z => by
      obtain ⟨q, hq⟩ := hprox z
      exact ⟨q, hq.1, by simp only [hh, hφdef]; rw [moreauEnvelope_eq hq]⟩)
    (by simp only [hh, hφdef]; rw [moreauEnvelope_eq hp])
    (fun y hy hyv => by
      apply huniq
      refine ⟨hy, fun z hz => ?_⟩
      obtain ⟨q, hq⟩ := hprox x
      have h1 := moreauEnvelope_le hq hz
      simp only [hh, hφdef] at hyv
      linarith)
    (by
      have hc : ContinuousOn (fun y => dist y x ^ 2 / (2 * η)) X := by fun_prop
      exact upperSemicontinuousOn_neg (hl.add hc.lowerSemicontinuousOn))
    (fun y hy => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le), norm_logMap, dist_comm,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hD y hy) (inv_nonneg.mpr hη.le))
    (hlog.const_smul η⁻¹)
    (fun ε hε => by
      set C := (zeta κmin D + |delta κmax (D + r)|) / (2 * η) with hC
      have hC0 : 0 ≤ C := by
        have := (zeta_pos κmin hD0).le
        positivity
      have hball : Metric.ball x (min r (ε / (C + 1))) ∈ 𝓝 x :=
        Metric.ball_mem_nhds x (lt_min hr (by positivity))
      filter_upwards [hball] with x' hx' y hy
      rw [Metric.mem_ball, dist_comm, lt_min_iff] at hx'
      have hexp := sq_dist_expansion hU hL hπ (hD y hy) hx'.1.le
      have he : h x' y - h x y - ⟪η⁻¹ • logMap x y, logMap x x'⟫ =
          (dist y x ^ 2 - dist y x' ^ 2 - 2 * ⟪logMap x y, logMap x x'⟫) / (2 * η) := by
        simp only [hh, real_inner_smul_left]
        field_simp
        ring
      rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * η)]
      have h1 : |dist y x ^ 2 - dist y x' ^ 2 - 2 * ⟪logMap x y, logMap x x'⟫| / (2 * η) ≤
          C * dist x x' ^ 2 := by
        rw [hC, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        exact hexp
      have h2 : C * dist x x' ≤ ε := by
        have := hx'.2
        rw [lt_div_iff₀ (by positivity)] at this
        nlinarith [dist_nonneg (x := x) (y := x')]
      calc _ ≤ C * dist x x' ^ 2 := h1
        _ = (C * dist x x') * dist x x' := by ring
        _ ≤ ε * dist x x' := mul_le_mul_of_nonneg_right h2 dist_nonneg)
  have e : ∀ y, (φ y - φ x - ⟪η⁻¹ • logMap x p, logMap x y⟫) / dist x y =
      -((moreauEnvelope X f η y - moreauEnvelope X f η x -
        ⟪-(η⁻¹ • logMap x p), logMap x y⟫) / dist x y) := by
    intro y
    simp only [hφdef, inner_neg_left]
    ring
  have := key.neg
  simp only [neg_zero] at this
  refine this.congr fun y => ?_
  rw [e y, neg_neg]

/-- **Uniqueness of proximal points** for a weakly convex function in every curvature. If `X`
is geodesically convex, `f` is `(-ρ)`-strongly convex along geodesics on `X`, `D` bounds the
distances from `x` to the points of geodesics of `X`, `D √κ < π` if `κ > 0`, and
`η⁻¹ δ_D > ρ`, then `x` has at most one proximal point. -/
theorem prox_unique_aux {κ : ℝ} (hL : CosineLower M κ) {X : Set M} (hX : GConvexSet X) {f : M → ℝ}
    {ρ η D : ℝ} (hη : 0 < η) (hf : StronglyGeodesicallyConvexOn X f (-ρ)) {x : M}
    (hD : ∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist x (geodesic a b t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) (hν : 0 < η⁻¹ * delta κ D - ρ) {p q : M}
    (hp : IsProximalPoint X f η x p) (hq : IsProximalPoint X f η x q) : q = p := by
  have hsq := (hL.stronglyGConvexOn_sqDist x hD hπ).stronglyGeodesicallyConvexOn hX
  have hmod : StronglyGeodesicallyConvexOn X (fun y => f y + dist y x ^ 2 / (2 * η))
      (η⁻¹ * delta κ D - ρ) := by
    intro a ha b hb t ht
    have h1 := hf a ha b hb t ht
    have h2 := mul_le_mul_of_nonneg_left (hsq a ha b hb t ht) (inv_nonneg.mpr hη.le)
    have e (s : ℝ) : s / (2 * η) = η⁻¹ * (s / 2) := by ring
    simp only [e]
    nlinarith [h1, h2]
  have hg := hmod.add_le_of_isMinOn hX hp.1 hp.2 hq.1
  have hq' := hq.2 p hp.1
  have hd : dist p q ^ 2 ≤ 0 := by
    have : (η⁻¹ * delta κ D - ρ) / 2 * dist p q ^ 2 ≤ 0 := by linarith
    nlinarith
  exact (dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hd (sq_nonneg _)))).symm

end Moreau

end Lemmata.RiemannianGD
