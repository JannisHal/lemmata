module

public import Lemmata.RiemannianStronglyConvexSets.Proof.Relations

@[expose] public section

/-!
# Sublevel sets

The gradient bound of Lemma 5.1 fails for a minimizer over a proper subset and for a distance
other than that of the space. With the exponential map, a global lower bound and smoothness
with respect to `d` with `d ≤ L_M ‖log‖`, the bound holds with the extra factor `L_M²`. Given a
gradient bound of this type, the sublevel sets of a smooth, strongly convex function are
geodesically strongly convex (Theorem 5.2), with no strict convexity assumption.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian
open scoped RealInnerProductSpace

/-- **Lemma 5.1 fails for a constrained minimizer.** On `C = [0, 1]` the function `f(x) = x`
is convex and `L`-smooth for every `L ≥ 0`, and `0` minimizes it on `C`, but its gradient at
`0` is `1`, larger than `√(2 L (f(0) - f(0))) = 0`. -/
theorem constrained_minimizer_fails (L : ℝ) (hL : 0 ≤ L) :
    GSmoothOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x) (fun _ => (1 : ℝ)) L ∧
    GConvexOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x) (fun _ => (1 : ℝ)) ∧
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ y ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ y) ∧
    √(2 * L * (0 - 0)) < ‖(1 : ℝ)‖ := by
  refine ⟨fun x _ y _ => ?_, fun x _ y _ => ?_, ⟨le_rfl, zero_le_one⟩, fun y hy => hy.1, ?_⟩
  · change y ≤ x + ⟪(1 : ℝ), y - x⟫ + L / 2 * dist x y ^ 2
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    nlinarith [sq_nonneg (dist x y)]
  · change x + ⟪(1 : ℝ), y - x⟫ ≤ y
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    linarith
  · simp

/-- **Lemma 5.1 fails for a distance other than that of the space.** On the real line with
`d(x, y) = 2 |x - y|`, so that `2 ‖log_x y‖ ≤ d(x, y) ≤ 2 ‖log_x y‖`, the function `x² / 2` is
smooth with respect to `d` with `L = 1/4` on the whole line and has the global minimizer `0`
with gradient `0`; but at `x = 1` the gradient is `1`, larger than
`√(2 L (f(1) - f(0))) = 1/2`. -/
theorem distance_factor_fails :
    DistanceEquivalence (fun x y : ℝ => 2 * dist x y) 2 2 ∧
    GSmoothWrt (fun x y : ℝ => 2 * dist x y) Set.univ (fun x : ℝ => x ^ 2 / 2) (fun x => x)
      (1 / 4) ∧
    (∀ y : ℝ, (0 : ℝ) ^ 2 / 2 ≤ y ^ 2 / 2) ∧
    √(2 * (1 / 4) * ((1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2)) < ‖(1 : ℝ)‖ := by
  refine ⟨fun x y => ?_, fun x _ y _ => ?_, fun y => by nlinarith [sq_nonneg y], ?_⟩
  · rw [norm_logMap]; exact ⟨le_rfl, le_rfl⟩
  · change y ^ 2 / 2 ≤ x ^ 2 / 2 + ⟪x, y - x⟫ + 1 / 4 / 2 * (2 * dist x y) ^ 2
    simp only [RCLike.inner_apply, conj_trivial, Real.dist_eq]
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (y - x)]
  · rw [show (2 : ℝ) * (1 / 4) * ((1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **The gradient bound** (Lemma 5.1, corrected). If `M` has an exponential map, `d ≤ L_M ‖log‖`,
`f` is `L`-smooth with respect to `d` on all of `M` and `m ≤ f` everywhere, then
`‖grad x‖² ≤ 2 L L_M² (f(x) - m)`. For `d` the distance of `M` the factor `L_M²` is `1`. -/
theorem gradient_bound [HasExpMap M T] {d : M → M → ℝ} {l L₀ : ℝ}
    (hd : DistanceEquivalence d l L₀) (hl : 0 ≤ l) (hL₀ : 0 < L₀) {f : M → ℝ} {grad : ∀ x, T x} {L : ℝ}
    (hL : 0 < L) (hf : GSmoothWrt d Set.univ f grad L) {m : ℝ} (hm : ∀ y, m ≤ f y) (x : M) :
    ‖grad x‖ ^ 2 ≤ 2 * L * L₀ ^ 2 * (f x - m) := by
  set c := 1 / (L * L₀ ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set y := expMap x (-(c • grad x)) with hy
  have hlog : logMap x y = -(c • grad x) := logMap_expMap x _
  have h1 := hf x trivial y trivial
  have hdy : d x y ^ 2 ≤ L₀ ^ 2 * (c ^ 2 * ‖grad x‖ ^ 2) := by
    have h2 := hd x y
    rw [hlog, norm_neg, norm_smul, Real.norm_of_nonneg hc0.le] at h2
    have h0 : 0 ≤ d x y := le_trans (by positivity) h2.1
    calc d x y ^ 2 ≤ (L₀ * (c * ‖grad x‖)) ^ 2 := pow_le_pow_left₀ h0 h2.2 2
      _ = L₀ ^ 2 * (c ^ 2 * ‖grad x‖ ^ 2) := by ring
  rw [hlog, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h3 := hm y
  have e : L / 2 * (L₀ ^ 2 * (c ^ 2 * ‖grad x‖ ^ 2)) = c / 2 * ‖grad x‖ ^ 2 := by
    rw [hc]; field_simp
  have h4 : f y ≤ f x - c / 2 * ‖grad x‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hdy (by positivity : (0 : ℝ) ≤ L / 2)]
  have h5 : c / 2 * ‖grad x‖ ^ 2 ≤ f x - m := by linarith
  have e2 : 2 * L * L₀ ^ 2 * (c / 2 * ‖grad x‖ ^ 2) = ‖grad x‖ ^ 2 := by rw [hc]; field_simp
  calc ‖grad x‖ ^ 2 = 2 * L * L₀ ^ 2 * (c / 2 * ‖grad x‖ ^ 2) := e2.symm
    _ ≤ 2 * L * L₀ ^ 2 * (f x - m) := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- `√(s - e) ≤ √s - e / (2 √s)` for `e ≤ s`, `s > 0`. -/
theorem sqrt_sub_le {s e : ℝ} (hs : 0 < s) (hes : e ≤ s) :
    √(s - e) ≤ √s - e / (2 * √s) := by
  have hq : 0 < √s := Real.sqrt_pos.mpr hs
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
  have h0 : 0 ≤ √s - e / (2 * √s) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have e2 : (√s - e / (2 * √s)) ^ 2 = s - e + (e / (2 * √s)) ^ 2 := by
    rw [sub_sq, hsq]
    field_simp
  calc √(s - e) ≤ √((√s - e / (2 * √s)) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [e2]; nlinarith [sq_nonneg (e / (2 * √s))])
    _ = √s - e / (2 * √s) := Real.sqrt_sq h0

/-- **Sublevel sets are geodesically strongly convex** (Theorem 5.2, corrected). Let
`Q = {x | f(x) ≤ f* + s}` with `s > 0` and `α = μ / (4 K √s)`, and suppose: `d ≥ l ‖log‖` with
`l > 0`; `f` is `μ`-strongly convex with respect to `d` along geodesics between points of `Q`, and
`f* ≤ f` on `Q`; the gradient bound `‖grad x‖ ≤ 2 l K √(f(x) - f*)` holds on `Q`; and `f` is
`L`-smooth with respect to `d`, with `L ≤ 2 K²`, from each point of `Q` to each point of a set
`N` that contains the balls `{z | d(γ_{xy}(t), z) ≤ α t (1 - t) d(x, y)²}` for `x, y ∈ Q`. Then
`Q` is geodesically `α`-strongly convex with respect to `d`. -/
theorem sublevel_stronglyConvex {d : M → M → ℝ} {l L₀ : ℝ} (hd : DistanceEquivalence d l L₀)
    (hl : 0 < l) {f : M → ℝ} {grad : ∀ x, T x} {fstar s μ L K : ℝ} (hs : 0 < s) (hK : 0 < K)
    (hLK : L ≤ 2 * K ^ 2) (hμ : 0 ≤ μ)
    (hconv : StronglyConvexWrt d {x | f x ≤ fstar + s} f μ)
    (hlow : ∀ x, f x ≤ fstar + s → fstar ≤ f x)
    (hgrad : ∀ x, f x ≤ fstar + s → ‖grad x‖ ≤ 2 * l * K * √(f x - fstar))
    {N : Set M} (hsmooth : ∀ x, f x ≤ fstar + s → ∀ z ∈ N,
      f z ≤ f x + ⟪grad x, logMap x z⟫ + L / 2 * d x z ^ 2)
    (hN : ∀ x y, f x ≤ fstar + s → f y ≤ fstar + s → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      d (geodesic x y t) z ≤ μ / (4 * K * √s) * (t * (1 - t)) * d x y ^ 2 → z ∈ N) :
    GeodesicStronglyConvex d {x | f x ≤ fstar + s} (μ / (4 * K * √s)) := by
  intro x hx y hy t ht z hz
  change f x ≤ fstar + s at hx
  change f y ≤ fstar + s at hy
  change f z ≤ fstar + s
  set γ := geodesic x y t
  set D := d x y
  set α := μ / (4 * K * √s) with hα
  have hq : 0 < √s := Real.sqrt_pos.mpr hs
  have htt : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  set e := μ / 2 * (t * (1 - t)) * D ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  -- the point of the geodesic
  have hγ : f γ ≤ fstar + s - e := by
    have := hconv x hx y hy t ht
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left hy ht.1]
  have hγQ : f γ ≤ fstar + s := by linarith
  set a := f γ - fstar with ha
  have ha0 : 0 ≤ a := by linarith [hlow γ hγQ]
  have hes : e ≤ s := by linarith
  -- the distance from the point of the geodesic
  set δ := d γ z with hδ
  have hδ0 : 0 ≤ δ := le_trans (mul_nonneg hl.le (norm_nonneg _)) (hd γ z).1
  have hzN : z ∈ N := hN x y hx hy t ht z hz
  have hlog : ‖logMap γ z‖ ≤ δ / l := by
    rw [le_div_iff₀ hl, mul_comm]; exact (hd γ z).1
  -- smoothness, Cauchy–Schwarz and the gradient bound
  have h1 := hsmooth γ hγQ z hzN
  have h2 : ⟪grad γ, logMap γ z⟫ ≤ 2 * K * √a * δ := by
    calc ⟪grad γ, logMap γ z⟫ ≤ ‖grad γ‖ * ‖logMap γ z‖ := real_inner_le_norm _ _
      _ ≤ (2 * l * K * √a) * (δ / l) :=
          mul_le_mul (hgrad γ hγQ) hlog (norm_nonneg _) (by positivity)
      _ = 2 * K * √a * δ := by field_simp
  have h3 : L / 2 * δ ^ 2 ≤ K ^ 2 * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hsa : √a ^ 2 = a := Real.sq_sqrt ha0
  have h4 : f z - fstar ≤ (√a + K * δ) ^ 2 := by nlinarith
  -- the bound on the sum
  have h5 : √a ≤ √s - e / (2 * √s) :=
    (Real.sqrt_le_sqrt (by linarith)).trans (sqrt_sub_le hs hes)
  have h6 : K * δ ≤ e / (2 * √s) := by
    have h7 : K * δ ≤ K * (α * (t * (1 - t)) * D ^ 2) := mul_le_mul_of_nonneg_left hz hK.le
    have e8 : K * (α * (t * (1 - t)) * D ^ 2) = e / (2 * √s) := by
      rw [hα, he]; field_simp; ring
    linarith
  have h9 : √a + K * δ ≤ √s := by linarith
  have h10 : (√a + K * δ) ^ 2 ≤ s := by
    calc (√a + K * δ) ^ 2 ≤ √s ^ 2 := pow_le_pow_left₀ (by positivity) h9 2
      _ = s := Real.sq_sqrt hs.le
  linarith

/-- **Sublevel sets with the distance of the space** (Theorem 5.2 with `d` the distance of `M`).
If `M` has an exponential map, `f` is `L`-smooth on `M`, `f* ≤ f` everywhere and `f` is
`μ`-strongly convex along geodesics in `Q = {x | f(x) ≤ f* + s}`, then `Q` is geodesically
strongly convex with the modulus `μ / (2 √(2 s L))` of the paper. -/
theorem sublevel_geodesicStronglyConvex [HasExpMap M T] {f : M → ℝ} {grad : ∀ x, T x}
    {fstar s μ L : ℝ} (hs : 0 < s) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hsmooth : GSmoothOn Set.univ f grad L)
    (hconv : StronglyGeodesicallyConvexOn {x | f x ≤ fstar + s} f μ)
    (hmin : ∀ y, fstar ≤ f y) :
    GeodesicStronglyConvex dist {x | f x ≤ fstar + s} (μ / (2 * √(2 * s * L))) := by
  have hd : DistanceEquivalence (dist : M → M → ℝ) 1 1 := fun x y => by
    rw [norm_logMap, one_mul]; exact ⟨le_rfl, le_rfl⟩
  have hK : 0 < √(L / 2) := Real.sqrt_pos.mpr (by positivity)
  have hKsq : √(L / 2) ^ 2 = L / 2 := Real.sq_sqrt (by positivity)
  have he : 4 * √(L / 2) * √s = 2 * √(2 * s * L) := by
    have h1 : 0 ≤ 4 * √(L / 2) * √s := by positivity
    have h2 : 0 ≤ 2 * √(2 * s * L) := by positivity
    have h3 : (4 * √(L / 2) * √s) ^ 2 = (2 * √(2 * s * L)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hKsq, Real.sq_sqrt hs.le, Real.sq_sqrt (by positivity)]
      ring
    exact (pow_left_inj₀ h1 h2 two_ne_zero).mp h3
  rw [← he]
  refine sublevel_stronglyConvex hd one_pos hs hK (by rw [hKsq]; linarith) hμ hconv
    (fun x _ => hmin x) (fun x _ => ?_) (N := Set.univ) (fun x _ z _ => hsmooth x trivial z trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
  have hb := gradient_bound hd zero_le_one one_pos hL hsmooth hmin x
  rw [one_pow, mul_one] at hb
  have hx0 : 0 ≤ f x - fstar := sub_nonneg.mpr (hmin x)
  rw [mul_one]
  calc ‖grad x‖ = √(‖grad x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(2 * L * (f x - fstar)) := Real.sqrt_le_sqrt hb
    _ = 2 * √(L / 2) * √(f x - fstar) := by
      rw [Real.sqrt_mul (by positivity), show 2 * L = 2 ^ 2 * (L / 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

end Lemmata.RiemannianStronglyConvexSets
