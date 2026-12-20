module

public import Lemmata.RiemannianOptimism.Proof.Step

@[expose] public section

/-!
# One step of RIOD with inexact updates

The parts of the inequality for a step with inexact updates: the bound for the loss at the new
secondary point, the bound for the hint, the two error terms that arise when the gradient of the
hint is moved from the exact proximal point to the played point, and the bounds between the
distances of the points involved.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **The loss at the new point.** If `p` is a proximal point of `x` for the loss and `b ∈ X`
has a value of the proximal problem that exceeds the minimal one by at most `ε d(x, p)²`, then
`ℓ(b) - ℓ(u) ≤ (d(x, u)² - (1 + μ η) d(p, u)² - d(b, x)² + 2 η ε d(x, p)²) / (2 η)`. -/
theorem loss_step_le {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ : M → ℝ} {g : ∀ x, T x} {μ η ε : ℝ}
    (hη : 0 < η) (hℓ : StronglyGConvexOn X ℓ g μ) {x p b u : M}
    (hp : IsProximalPoint X ℓ η x p)
    (hvb : ℓ b + dist b x ^ 2 / (2 * η) ≤ ℓ p + dist p x ^ 2 / (2 * η) + ε * dist x p ^ 2)
    (hu : u ∈ X) :
    ℓ b - ℓ u ≤ 1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist p u ^ 2 - dist b x ^ 2 +
      2 * η * ε * dist x p ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (2 * η) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcη : c * η = 1 / 2 := by rw [hc]; field_simp
  have hinv : η⁻¹ = 2 * c := by rw [hc]; field_simp
  have e1 : dist b x ^ 2 / (2 * η) = c * dist b x ^ 2 := by rw [hc]; ring
  have e2 : dist p x ^ 2 / (2 * η) = c * dist p x ^ 2 := by rw [hc]; ring
  rw [e1, e2] at hvb
  rw [← hc]
  have hsub := hU.isSubgradientOn_of_isProximalPoint hX (hℓ.stronglyGeodesicallyConvexOn hX)
    hη hp
  have h1 := hsub u hu
  rw [real_inner_smul_left, hinv] at h1
  have h2 := hL.of_nonpos hκ p x u
  have h3 : c * (dist p x ^ 2 + dist p u ^ 2 - dist x u ^ 2) ≤
      c * (2 * ⟪logMap p x, logMap p u⟫) := mul_le_mul_of_nonneg_left h2 hc0.le
  have h4 : μ / 2 * dist p u ^ 2 = c * (μ * η * dist p u ^ 2) := by
    calc μ / 2 * dist p u ^ 2 = c * η * (μ * dist p u ^ 2) := by rw [hcη]; ring
      _ = c * (μ * η * dist p u ^ 2) := by ring
  have h5 : c * (2 * η * ε * dist x p ^ 2) = ε * dist x p ^ 2 := by
    calc c * (2 * η * ε * dist x p ^ 2) = c * η * (2 * ε * dist x p ^ 2) := by ring
      _ = ε * dist x p ^ 2 := by rw [hcη]; ring
  nlinarith

/-- **The hint at its proximal point.** If `q` is a proximal point of `x` for the smooth hint
`h`, then `⟪gh q, -logMap q b⟫ ≤ (d(x, b)² - d(q, b)² - d(q, x)²) / (2 η)` for `b ∈ X`. -/
theorem hint_step_le {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ x, T x} {Lh η : ℝ}
    (hη : 0 < η) (hs : GSmoothOn X h gh Lh) {x q b : M} (hq : IsProximalPoint X h η x q)
    (hb : b ∈ X) :
    ⟪gh q, -logMap q b⟫ ≤ 1 / (2 * η) * (dist x b ^ 2 - dist q b ^ 2 - dist q x ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (2 * η) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hinv : η⁻¹ = 2 * c := by rw [hc]; field_simp
  rw [← hc]
  have h1 := inner_le_of_isProximalPoint hU hX hs hη hq hb
  rw [hinv] at h1
  have h2 := hL.of_nonpos hκ q x b
  have h3 : c * (dist q x ^ 2 + dist q b ^ 2 - dist x b ^ 2) ≤
      c * (2 * ⟪logMap q x, logMap q b⟫) := mul_le_mul_of_nonneg_left h2 hc0.le
  rw [inner_neg_right]
  nlinarith

/-- The decomposition of the inner product at the exact proximal point `q` into the inner
product at the played point `a` and two error terms. -/
theorem inner_hint_eq (gh : ∀ x, T x) (q a b : M) :
    ⟪gh q, logMap q b⟫ = ⟪gh q - transport a q (gh a), logMap q b⟫ + ⟪gh a, logMap a b⟫ +
      ⟪transport a q (gh a), logMap q b - transport a q (logMap a b)⟫ := by
  have h : ⟪transport a q (gh a), transport a q (logMap a b)⟫ = ⟪gh a, logMap a b⟫ :=
    (transport a q).inner_map_map _ _
  rw [inner_sub_left, inner_sub_right, h]
  ring

/-- **The first error term**: the change of the gradient of the hint between `q` and `a`. -/
theorem err_one_le {X : Set M} {gh : ∀ x, T x} {L η : ℝ} (hη : 0 < η)
    (hlip : GLipschitzGradOn X gh L) {q a b : M} (hq : q ∈ X) (ha : a ∈ X) :
    ⟪gh q - transport a q (gh a), logMap q b⟫ ≤
      1 / (2 * η) * (8 * η ^ 2 * L ^ 2 * dist a q ^ 2 + dist q b ^ 2 / 8) := by
  have h1 := hlip q hq a ha
  have h2 : ⟪gh q - transport a q (gh a), logMap q b⟫ ≤
      ‖gh q - transport a q (gh a)‖ * dist q b := by
    have := real_inner_le_norm (gh q - transport a q (gh a)) (logMap q b)
    rwa [norm_logMap] at this
  have h3 : ‖gh q - transport a q (gh a)‖ * dist q b ≤ L * dist q a * dist q b :=
    mul_le_mul_of_nonneg_right h1 dist_nonneg
  have h4 : 1 / (2 * η) * (8 * η ^ 2 * L ^ 2 * dist a q ^ 2 + dist q b ^ 2 / 8) -
      L * dist q a * dist q b = (8 * η * L * dist q a - dist q b) ^ 2 / (16 * η) := by
    rw [dist_comm a q]
    field_simp
    ring
  have h5 : 0 ≤ (8 * η * L * dist q a - dist q b) ^ 2 / (16 * η) := by positivity
  linarith

/-- The real inequality behind the second error term. -/
theorem err_two_real {G Z A B D s k E Δ η : ℝ} (hZ0 : 0 ≤ Z) (hB : 0 ≤ B) (hD0 : 0 ≤ D)
    (hD : D ≤ A + B) (hs : s ^ 2 = k) (hZ : Z ≤ 1 + s * (D + B)) (hE : 0 < E) (hΔ : 0 < Δ)
    (hη : 0 < η) :
    G * Z * A ≤ E * Δ / 2 + 1 / (2 * η) *
      ((Δ / 12 + 2 * η * G ^ 2 * (E⁻¹ + 48 * k * η) * Δ⁻¹) * A ^ 2 + Δ / 8 * B ^ 2) := by
  have hk : 0 ≤ k := hs ▸ sq_nonneg s
  obtain ⟨w, hw⟩ : ∃ w, w = 1 + 48 * k * E * η := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by rw [hw]; nlinarith [mul_nonneg (mul_nonneg hk hE.le) hη.le]
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw1
  obtain ⟨α, hα⟩ : ∃ α, α = E * Δ / (4 * w) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  -- Young's inequality
  have hY : G * Z * A ≤ α * Z ^ 2 + (G * A) ^ 2 / (4 * α) := by
    have h1 : α * Z ^ 2 + (G * A) ^ 2 / (4 * α) - G * Z * A =
        (2 * α * Z - G * A) ^ 2 / (4 * α) := by
      field_simp
      ring
    have h2 : 0 ≤ (2 * α * Z - G * A) ^ 2 / (4 * α) := by positivity
    linarith
  -- the square of the constant
  have hZ2 : Z ^ 2 ≤ 2 + 8 * k * A ^ 2 + 12 * k * B ^ 2 := by
    have h1 : Z ^ 2 ≤ (1 + s * (D + B)) ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
    have h2 : (1 + s * (D + B)) ^ 2 ≤ 2 + 2 * k * (D + B) ^ 2 := by
      rw [← hs]
      nlinarith [sq_nonneg (1 - s * (D + B))]
    have h3 : (D + B) ^ 2 ≤ 3 * A ^ 2 + 6 * B ^ 2 := by
      have h4 : (D + B) ^ 2 ≤ (A + 2 * B) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg (A - B)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hk, mul_nonneg hk (sq_nonneg A)]
  have h5 : α * Z ^ 2 ≤ α * (2 + 8 * k * A ^ 2 + 12 * k * B ^ 2) :=
    mul_le_mul_of_nonneg_left hZ2 hα0.le
  -- the three parts
  have h6 : α * 2 ≤ E * Δ / 2 := by
    rw [hα, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hE hΔ]
  have h7 : α * (4 * k) ≤ Δ / (48 * η) := by
    rw [hα, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), hw]
    nlinarith [mul_pos hE hΔ, mul_nonneg (mul_nonneg hk hE.le) hΔ.le, mul_pos hΔ hη]
  have h8 : α * (8 * k * A ^ 2 + 12 * k * B ^ 2) ≤
      Δ / (48 * η) * (2 * A ^ 2 + 3 * B ^ 2) := by
    have : α * (8 * k * A ^ 2 + 12 * k * B ^ 2) = α * (4 * k) * (2 * A ^ 2 + 3 * B ^ 2) := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h7 (by positivity)
  have h9 : (G * A) ^ 2 / (4 * α) =
      1 / (2 * η) * (2 * η * G ^ 2 * (E⁻¹ + 48 * k * η) * Δ⁻¹ * A ^ 2) := by
    rw [hα, hw]
    field_simp
  have h10 : Δ / (48 * η) * (2 * A ^ 2 + 3 * B ^ 2) =
      1 / (2 * η) * (Δ / 12 * A ^ 2 + Δ / 8 * B ^ 2) := by
    field_simp
    ring
  have h11 : 1 / (2 * η) * ((Δ / 12 + 2 * η * G ^ 2 * (E⁻¹ + 48 * k * η) * Δ⁻¹) * A ^ 2 +
      Δ / 8 * B ^ 2) = 1 / (2 * η) * (Δ / 12 * A ^ 2 + Δ / 8 * B ^ 2) +
        1 / (2 * η) * (2 * η * G ^ 2 * (E⁻¹ + 48 * k * η) * Δ⁻¹ * A ^ 2) := by ring
  rw [h11, ← h9, ← h10]
  linarith

/-- **The second error term**: the change of the logarithm of `b` between `q` and `a`. -/
theorem err_two_le {κmin κmax : ℝ} (hL : CosineLower M κmax) (hH : HessianBound M κmin κmax)
    (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) (gh : ∀ x, T x) {E Δ η : ℝ} (hE : 0 < E) (hΔ : 0 < Δ)
    (hη : 0 < η) (q a b : M) :
    ⟪transport a q (gh a), logMap q b - transport a q (logMap a b)⟫ ≤
      E * Δ / 2 + 1 / (2 * η) *
        ((Δ / 12 + 2 * η * ‖gh a‖ ^ 2 * (E⁻¹ + 48 * -κmin * η) * Δ⁻¹) * dist a q ^ 2 +
          Δ / 8 * dist q b ^ 2) := by
  have h1 : ⟪transport a q (gh a), logMap q b - transport a q (logMap a b)⟫ ≤
      ‖gh a‖ * ‖transport a q (logMap a b) - logMap q b‖ := by
    have := real_inner_le_norm (transport a q (gh a))
      (logMap q b - transport a q (logMap a b))
    rwa [norm_transport, norm_sub_rev] at this
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist b (geodesic q a t) ≤ max (dist b q) (dist b a) :=
    fun t ht => hL.dist_geodesic_le_max hκ q a b ht
  have h2 := hH.norm_transport_logMap_sub_le hκ q a b hD
  have hm0 : 0 ≤ max (dist b q) (dist b a) := le_max_of_le_left dist_nonneg
  have h3 := zeta_le κmin hm0
  have h4 : max (dist b q) (dist b a) ≤ dist a b + dist q b := by
    rw [dist_comm b q, dist_comm b a]
    exact max_le (by linarith [dist_nonneg (x := a) (y := b)])
      (by linarith [dist_nonneg (x := q) (y := b)])
  have h5 : zeta κmin (max (dist b q) (dist b a)) ≤ 1 + √(-κmin) * (dist a b + dist q b) := by
    have := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (-κmin))
    linarith
  have h6 : dist a b ≤ dist a q + dist q b := dist_triangle a q b
  have h7 := err_two_real (G := ‖gh a‖) (Z := zeta κmin (max (dist b q) (dist b a)))
    (A := dist a q) (B := dist q b) (D := dist a b) (s := √(-κmin)) (k := -κmin) (E := E)
    (Δ := Δ) (η := η) (zeta_pos κmin hm0).le dist_nonneg dist_nonneg h6
    (Real.sq_sqrt (by linarith)) h5 hE hΔ hη
  have h8 : ‖gh a‖ * ‖transport a q (logMap a b) - logMap q b‖ ≤
      ‖gh a‖ * (zeta κmin (max (dist b q) (dist b a)) * dist q a) :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  rw [dist_comm q a] at h8
  calc ⟪transport a q (gh a), logMap q b - transport a q (logMap a b)⟫
      ≤ ‖gh a‖ * (zeta κmin (max (dist b q) (dist b a)) * dist a q) := h1.trans h8
    _ = ‖gh a‖ * zeta κmin (max (dist b q) (dist b a)) * dist a q := by ring
    _ ≤ _ := h7

/-! ### Distances -/

/-- The distance from the exact point `p` to the comparator in terms of the distance from the
inexact point `b`, with a free parameter `Δ`. -/
theorem neg_sq_dist_le_mul {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (b p u : M) : -dist p u ^ 2 ≤ (Δ - 1) * dist b u ^ 2 + Δ⁻¹ * dist b p ^ 2 := by
  have h1 := hL.of_nonpos hκ b p u
  have h2 : ⟪logMap b p, logMap b u⟫ ≤ dist b p * dist b u := by
    have := real_inner_le_norm (logMap b p) (logMap b u)
    rwa [norm_logMap, norm_logMap] at this
  have h3 : Δ * dist b u ^ 2 + Δ⁻¹ * dist b p ^ 2 - 2 * (dist b p * dist b u) =
      (Δ * dist b u - dist b p) ^ 2 / Δ := by
    field_simp
    ring
  have h4 : 0 ≤ (Δ * dist b u - dist b p) ^ 2 / Δ := by positivity
  nlinarith [sq_nonneg (dist b p)]

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
theorem neg_sq_dist_le_half (b p u : M) :
    -dist p u ^ 2 ≤ -(1 / 2) * dist b u ^ 2 + dist b p ^ 2 := by
  have h := dist_triangle b p u
  nlinarith [sq_nonneg (dist b p - dist p u), dist_nonneg (x := b) (y := u),
    dist_nonneg (x := b) (y := p), dist_nonneg (x := p) (y := u)]

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- The distance from `x` to the exact point `p` in terms of the distances from the exact
point `q` of the hint. -/
theorem sq_dist_exact_le {e : ℝ} {x q p b : M} (hbp : dist b p ^ 2 ≤ e * dist x p ^ 2) :
    (1 - 4 * e) * dist x p ^ 2 ≤ 2 * dist q x ^ 2 + 4 * dist q b ^ 2 := by
  have h1 : dist x p ≤ dist x q + dist q p := dist_triangle x q p
  have h2 : dist q p ≤ dist q b + dist b p := dist_triangle q b p
  rw [dist_comm x q] at h1
  nlinarith [sq_nonneg (dist q x - dist q p), sq_nonneg (dist q b - dist b p),
    dist_nonneg (x := x) (y := p), dist_nonneg (x := q) (y := p),
    dist_nonneg (x := q) (y := x), dist_nonneg (x := q) (y := b),
    dist_nonneg (x := b) (y := p),
    pow_le_pow_left₀ (dist_nonneg (x := x) (y := p)) h1 2,
    pow_le_pow_left₀ (dist_nonneg (x := q) (y := p)) h2 2]

/-! ### Retaining the loss modulus -/

/-- Compare with `b` itself in the loss inequality. The full modulus of the
proximal objective, including the loss modulus, controls the squared error. -/
theorem loss_error {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ : M → ℝ} {g : ∀ x, T x} {μ η ε : ℝ}
    (hη : 0 < η) (hℓ : StronglyGConvexOn X ℓ g μ) {x p b : M}
    (hp : IsProximalPoint X ℓ η x p) (hb : b ∈ X)
    (hvb : ℓ b + dist b x ^ 2 / (2 * η) ≤ ℓ p + dist p x ^ 2 / (2 * η) + ε * dist x p ^ 2) :
    (1 + μ * η) * dist b p ^ 2 ≤ 2 * η * ε * dist x p ^ 2 := by
  have h := loss_step_le hU hL hκ hX hη hℓ hp hvb hb
  rw [sub_self,dist_comm x b,dist_comm p b] at h
  linarith only [nonneg_of_mul_nonneg_right h (by positivity)]

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- Exchange the entire comparator penalty at once. The multiplier on the
proximal error is exactly the one budgeted by the original assembly. -/
theorem loss_exchange {m Δ β e : ℝ} (hm : 0 ≤ m) (hΔ : 0 < Δ)
    (hβ : β ≤ (1 + Δ) / (1 + 2 * Δ)) (b p u : M) (he : (1 + m) * dist b p ^ 2 ≤ e) :
    -(1 + m) * dist p u ^ 2 ≤ (Δ - 1 - m * β) * dist b u ^ 2 + (Δ⁻¹ + 1) * e := by
  let w := (1 + Δ) / (1 + 2 * Δ)
  have hw : 1 - Δ ≤ w := by
    unfold w; rw [le_div_iff₀ (by positivity)]; nlinarith only [sq_nonneg Δ]
  have ht : w * dist b u ^ 2 ≤ dist p u ^ 2 + (Δ⁻¹ + 1) * dist b p ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle b p u) 2)
      (by unfold w; positivity : 0 ≤ w)).trans ?_
    unfold w; field_simp
    nlinarith only [sq_nonneg (Δ * dist p u - (1 + Δ) * dist b p)]
  have hc : 1 - Δ + m * β ≤ (1 + m) * w := by
    have hb : β ≤ w := hβ
    linarith only [hw,mul_le_mul_of_nonneg_left hb hm]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (dist b u)),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 + m),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Δ⁻¹ + 1)]

/-! ### The step -/

/-- The arithmetic of the step: the bounds for the loss, the hint, the two error terms and the
distances give the inequality of the step. The real numbers stand for the values of the loss,
for inner products and for squared distances. -/
theorem riod_assembly {c e r Q m K Δ β E la lu lb ig ih iq I1 I2 Xu Pu Bx Xp Qb Qx Aq Bu : ℝ}
    (hc0 : 0 < c) (hr0 : 0 ≤ r) (hre : r * (1 - 4 * e) = e) (her : e ≤ r)
    (hQ0 : 0 ≤ Q) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hQb : 0 ≤ Qb) (hQx : 0 ≤ Qx)
    (A : lb - lu ≤ c * (Xu - (1 + m) * Pu - Bx + e * Xp))
    (B : -iq ≤ c * (Bx - Qb - Qx)) (Cd : iq = I1 + ih + I2)
    (D1 : I1 ≤ c * (K * Aq + Qb / 8))
    (E2 : I2 ≤ E * Δ / 2 + c * ((Δ / 12 + Q * Δ⁻¹) * Aq + Δ / 8 * Qb))
    (F2 : Aq ≤ e * Qx) (F5 : la + ig ≤ lb)
    (F9 : -(1 + m) * Pu ≤ (Δ - 1 - m * β) * Bu + (Δ⁻¹ + 1) * (e * Xp))
    (F11 : (1 - 4 * e) * Xp ≤ 2 * Qx + 4 * Qb) :
    la - lu ≤ -ig + ih + c * (Xu + (Δ - 1 - m * β) * Bu) +
      c * ((r * (9 + K + Δ⁻¹ * (4 + Q)) - 3 / 4) * Qb +
        (r * (9 + K + Δ⁻¹ * (4 + Q)) - 1) * Qx) + E * Δ / 2 := by
  have hΔi : 0 < Δ⁻¹ := inv_pos.mpr hΔ
  have S1 : c * (K * Aq) ≤ c * (K * (e * Qx)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F2 hK) hc0.le
  have S2 : c * ((Δ / 12 + Q * Δ⁻¹) * Aq) ≤ c * ((Δ / 12 + Q * Δ⁻¹) * (e * Qx)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F2 (by positivity)) hc0.le
  have S3 := mul_le_mul_of_nonneg_left F9 hc0.le
  have S5 : c * ((2 + Δ⁻¹) * (e * Xp)) ≤ c * ((2 + Δ⁻¹) * (r * (2 * Qx + 4 * Qb))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hc0.le
    have h1 := mul_le_mul_of_nonneg_left F11 hr0
    have h2 : r * ((1 - 4 * e) * Xp) = e * Xp := by rw [← mul_assoc, hre]
    linarith
  have K1 : c * ((1 / 8 + Δ / 8 - 1 + 4 * r * (2 + Δ⁻¹)) * Qb) ≤
      c * ((r * (9 + K + Δ⁻¹ * (4 + Q)) - 3 / 4) * Qb) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hQb) hc0.le
    nlinarith [mul_nonneg hr0 hK, mul_nonneg hr0 (mul_nonneg hΔi.le hQ0)]
  have K2 : c * ((K * e + (Δ / 12 + Q * Δ⁻¹) * e - 1 + 2 * r * (2 + Δ⁻¹)) * Qx) ≤
      c * ((r * (9 + K + Δ⁻¹ * (4 + Q)) - 1) * Qx) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hQx) hc0.le
    have h1 : K * e ≤ K * r := mul_le_mul_of_nonneg_left her hK
    have h2 : (Δ / 12 + Q * Δ⁻¹) * e ≤ (Δ / 12 + Q * Δ⁻¹) * r :=
      mul_le_mul_of_nonneg_left her (by positivity)
    nlinarith [mul_nonneg hr0 hΔi.le]
  linarith

/-- **One step of RIOD with inexact updates.** For a step from `x` with the exact proximal
points `q`, `p`, the played point `a` and the new point `b`, and for every `u ∈ X`,
`ℓ(a) - ℓ(u) ≤ ⟪g(a) - gh(a), -logMap a b⟫ + (d(x, u)² + (Δ - 1 - μηβ) d(b, u)²) / (2η)
  + ((C - 3/4) d(q, b)² + (C - 1) d(q, x)²) / (2η) + E Δ / 2`,
with the constant `C` of the error terms. -/
theorem riod_step_weighted {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    (hX : GConvexSet X) {ℓ h : M → ℝ} {g gh : ∀ x, T x} {μ L η ε Δ E : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) {β : ℝ} (hβ : β ≤ (1 + Δ) / (1 + 2 * Δ))
    (hℓ : StronglyGConvexOn X ℓ g μ) (hh : GConvexOn X h gh)
    (hlip : GLipschitzGradOn X gh L) {x q p a b u : M}
    (hstep : IsRIODStep X ℓ h η ε x q p a b) (hε : 0 ≤ ε) (hε4 : 2 * η * ε < 1 / 4)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hE : 0 < E) (hu : u ∈ X) :
    ℓ a - ℓ u ≤ ⟪g a - gh a, -logMap a b⟫ +
      1 / (2 * η) * (dist x u ^ 2 + (Δ - 1 - μ * η * β) * dist b u ^ 2) +
      1 / (2 * η) * ((riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 3 / 4) * dist q b ^ 2 +
        (riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 1) * dist q x ^ 2) + E * Δ / 2 := by
  obtain ⟨hq, hp, ha, hb, hva, hvb⟩ := hstep
  have hs : GSmoothOn X h gh L := hlip.gSmoothOn (gConvexOn_iff.mp hh) hX
  have hhc : GeodesicallyConvexOn X h := hh.geodesicallyConvexOn hX
  -- the parts of the inequality
  have A := loss_step_le hU hL hκ hX hη hℓ hp hvb hu
  have B := hint_step_le hU hL hκ hX hη hs hq hb
  have D1 := err_one_le (b := b) hη hlip hq.1 ha
  have E2 := err_two_le hL hH hκmin hκ gh hE hΔ hη q a b
  have F1 := loss_error hU hL hκ hX hη hℓ hp hb hvb
  have F9 := loss_exchange (mul_nonneg hμ hη.le) hΔ hβ b p u F1
  have F2 := sq_dist_le_of_isProximalPoint hU hL hκ hX hhc hη hq ha hva
  have F5 : ℓ a + ⟪g a, logMap a b⟫ ≤ ℓ b := by
    have h1 := hℓ a ha b hb
    have h2 : 0 ≤ μ / 2 * dist a b ^ 2 := by positivity
    linarith
  rw [dist_comm x q] at F2
  rw [dist_comm x b, inner_neg_right] at B
  have F11 := sq_dist_exact_le (q := q) ((le_mul_of_one_le_left (sq_nonneg (dist b p))
    (le_add_of_nonneg_right (mul_nonneg hμ hη.le))).trans F1)
  -- the constants
  have h14 : 0 < 1 - 4 * (2 * η * ε) := by linarith
  have hr0 : 0 ≤ 2 * η * ε / (1 - 4 * (2 * η * ε)) := by positivity
  have hre : 2 * η * ε / (1 - 4 * (2 * η * ε)) * (1 - 4 * (2 * η * ε)) = 2 * η * ε :=
    div_mul_cancel₀ _ h14.ne'
  have her : 2 * η * ε ≤ 2 * η * ε / (1 - 4 * (2 * η * ε)) := by
    rw [le_div_iff₀ h14]
    nlinarith only [sq_nonneg (2 * η * ε)]
  have hQ0 : 0 ≤ 2 * η * ‖gh a‖ ^ 2 * (E⁻¹ + 48 * -κmin * η) := by
    have : 0 ≤ -κmin := by linarith
    positivity
  have h := riod_assembly (c := 1 / (2 * η)) (m := μ * η) (K := 8 * η ^ 2 * L ^ 2)
    (by positivity) hr0 hre her hQ0 (by positivity) hΔ hΔ1
    (sq_nonneg (dist q b)) (sq_nonneg (dist q x)) A B
    (inner_hint_eq gh q a b) D1 E2 F2 F5 F9 F11
  rw [inner_sub_left, inner_neg_right, inner_neg_right, riodConstant]
  linarith

/-- Compatibility specialization with the original coefficient. -/
theorem riod_step_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    (hX : GConvexSet X) {ℓ h : M → ℝ} {g gh : ∀ x, T x} {μ L η ε Δ E : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (_hμη : μ * η ≤ 1) (hℓ : StronglyGConvexOn X ℓ g μ) (hh : GConvexOn X h gh)
    (hlip : GLipschitzGradOn X gh L) {x q p a b u : M}
    (hstep : IsRIODStep X ℓ h η ε x q p a b) (hε : 0 ≤ ε) (hε4 : 2 * η * ε < 1 / 4)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hE : 0 < E) (hu : u ∈ X) :
    ℓ a - ℓ u ≤ ⟪g a - gh a, -logMap a b⟫ +
      1 / (2 * η) * (dist x u ^ 2 + (Δ - 1 - μ * η / 2) * dist b u ^ 2) +
      1 / (2 * η) * ((riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 3 / 4) * dist q b ^ 2 +
        (riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 1) * dist q x ^ 2) + E * Δ / 2 := by
  have hβ : (1:ℝ)/2 ≤ (1 + Δ) / (1 + 2 * Δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  simpa only [mul_one_div] using riod_step_weighted hU hL hH hκmin hκ hX hη hμ hβ hℓ hh hlip
    hstep hε hε4 hΔ hΔ1 hE hu

end Lemmata.RiemannianOptimism
