module

public import Lemmata.ConstantCurvature.Defs.Distance
public import Lemmata.ConstantCurvature.Proof.Sinh
public import Lemmata.Riemannian.Main

@[expose] public section

/-!
# Logarithm, exponential map and parallel transport of hyperbolic space

In the ambient space the logarithm of `y` at `x` is `(d / sinh d) (y - cosh d · x)` with
`d = d(x, y)`, the exponential map is `exp_x ξ = cosh ‖ξ‖ · x + (sinh ‖ξ‖ / ‖ξ‖) ξ`, and the
parallel transport along the geodesic from `x` to `y` is
`ξ ↦ ξ + (mink y ξ / (1 - mink x y)) (x + y)`. The maps `pull` and `push` turn these into maps
between copies of `V`. With them hyperbolic space is a geodesic space in the sense of the core,
with tangent space `V` at every point, and it has an exponential map.

Lean's convention `0 / 0 = 0` gives the right values at distance zero: the logarithm of `x` at
`x` is `0`, and `exp_x 0 = x`.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace
open Lemmata.Riemannian

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Hyperbolic

/-! ### The logarithm -/

/-- **The logarithm in the ambient space**: `(d / sinh d) (y - cosh d · x)` with
`d = d(x, y)`. -/
noncomputable def ambLog (x y : Hyperbolic V) : ℝ × V :=
  (dist x y / Real.sinh (dist x y)) • (y.vec - Real.cosh (dist x y) • x.vec)

/-- The logarithm is tangent at `x`. -/
theorem mink_vec_ambLog (x y : Hyperbolic V) : mink x.vec (ambLog x y) = 0 := by
  rw [ambLog, mink_smul_right, mink_sub_right, mink_smul_right, mink_vec_self, mink_vec_vec]
  ring

theorem mink_sub_cosh_smul (x y : Hyperbolic V) :
    mink (y.vec - Real.cosh (dist x y) • x.vec) (y.vec - Real.cosh (dist x y) • x.vec) =
      Real.sinh (dist x y) ^ 2 := by
  simp only [mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, mink_vec_self,
    mink_comm y.vec x.vec, mink_vec_vec, Real.sinh_sq]
  ring

theorem mink_ambLog_self (x y : Hyperbolic V) : mink (ambLog x y) (ambLog x y) = dist x y ^ 2 := by
  rw [ambLog, mink_smul_left, mink_smul_right, mink_sub_cosh_smul]
  calc dist x y / Real.sinh (dist x y) *
        (dist x y / Real.sinh (dist x y) * Real.sinh (dist x y) ^ 2)
      = (dist x y / Real.sinh (dist x y) * Real.sinh (dist x y)) ^ 2 := by ring
    _ = dist x y ^ 2 := by rw [div_sinh_mul_sinh]

theorem ambLog_self (x : Hyperbolic V) : ambLog x x = 0 := by
  rw [ambLog, dist_self, zero_div, zero_smul]

/-- **The logarithm**, as a vector of `V`. -/
noncomputable def logVec (x y : Hyperbolic V) : V := pull x (ambLog x y)

theorem push_logVec (x y : Hyperbolic V) : push x (logVec x y) = ambLog x y :=
  push_pull x (mink_vec_ambLog x y)

theorem norm_logVec (x y : Hyperbolic V) : ‖logVec x y‖ = dist x y := by
  have h : ‖logVec x y‖ ^ 2 = dist x y ^ 2 := by
    rw [logVec, norm_pull_sq x (mink_vec_ambLog x y), mink_ambLog_self]
  exact (pow_left_inj₀ (norm_nonneg _) dist_nonneg two_ne_zero).mp h

theorem logVec_self (x : Hyperbolic V) : logVec x x = 0 := by
  rw [logVec, ambLog_self, map_zero]

/-- The inner product of two logarithms at the same point is the Minkowski product of the
ambient logarithms. -/
theorem inner_logVec (x y p : Hyperbolic V) :
    ⟪logVec x y, logVec x p⟫ = mink (ambLog x y) (ambLog x p) :=
  inner_pull x (mink_vec_ambLog x y) (mink_vec_ambLog x p)

/-! ### The exponential map -/

/-- **The exponential map**: the point `cosh ‖w‖ · x + (sinh ‖w‖ / ‖w‖) · push x w`. -/
noncomputable def expPt (x : Hyperbolic V) (w : V) : Hyperbolic V :=
  ⟨(Real.cosh ‖w‖ • x.vec + (Real.sinh ‖w‖ / ‖w‖) • push x w).2⟩

theorem vec_expPt (x : Hyperbolic V) (w : V) :
    (expPt x w).vec = Real.cosh ‖w‖ • x.vec + (Real.sinh ‖w‖ / ‖w‖) • push x w := by
  have h2 : mink (Real.cosh ‖w‖ • x.vec + (Real.sinh ‖w‖ / ‖w‖) • push x w) x.vec =
      -Real.cosh ‖w‖ := by
    rw [mink_add_left, mink_smul_left, mink_smul_left, mink_vec_self, mink_comm,
      mink_vec_push]
    ring
  have h1 : mink (Real.cosh ‖w‖ • x.vec + (Real.sinh ‖w‖ / ‖w‖) • push x w)
      (Real.cosh ‖w‖ • x.vec + (Real.sinh ‖w‖ / ‖w‖) • push x w) = -1 := by
    simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_vec_self,
      mink_vec_push, mink_comm (push x w) x.vec, mink_push, real_inner_self_eq_norm_sq]
    have h3 := sinh_div_mul_self ‖w‖
    have h4 := Real.cosh_sq ‖w‖
    calc Real.cosh ‖w‖ * (Real.cosh ‖w‖ * -1 + Real.sinh ‖w‖ / ‖w‖ * 0) +
          Real.sinh ‖w‖ / ‖w‖ * (Real.cosh ‖w‖ * 0 + Real.sinh ‖w‖ / ‖w‖ * ‖w‖ ^ 2)
        = (Real.sinh ‖w‖ / ‖w‖ * ‖w‖) ^ 2 - Real.cosh ‖w‖ ^ 2 := by ring
      _ = -1 := by rw [h3, h4]; ring
  exact vec_mk h1 (pos_of_mink_neg x h1 (by rw [h2]; linarith [Real.cosh_pos ‖w‖]))

theorem expPt_zero (x : Hyperbolic V) : expPt x 0 = x := by
  apply vec_injective
  rw [vec_expPt, norm_zero, Real.cosh_zero, one_smul, map_zero, smul_zero, add_zero]

theorem mink_vec_expPt (x : Hyperbolic V) (w : V) :
    mink x.vec (expPt x w).vec = -Real.cosh ‖w‖ := by
  rw [vec_expPt, mink_add_right, mink_smul_right, mink_smul_right, mink_vec_self, mink_vec_push]
  ring

theorem dist_expPt (x : Hyperbolic V) (w : V) : dist x (expPt x w) = ‖w‖ := by
  rw [dist_eq, mink_vec_expPt, neg_neg, Real.arcosh_cosh (norm_nonneg _)]

/-- The logarithm inverts the exponential map. -/
theorem logVec_expPt (x : Hyperbolic V) (w : V) : logVec x (expPt x w) = w := by
  by_cases hw : w = 0
  · rw [hw, expPt_zero, logVec_self]
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hs : Real.sinh ‖w‖ ≠ 0 := Real.sinh_ne_zero.mpr hr
  have h1 : ambLog x (expPt x w) = push x w := by
    rw [ambLog, dist_expPt, vec_expPt, add_sub_cancel_left, smul_smul]
    have : ‖w‖ / Real.sinh ‖w‖ * (Real.sinh ‖w‖ / ‖w‖) = 1 := by
      field_simp
    rw [this, one_smul]
  rw [logVec, h1, pull_push]

/-- The exponential map inverts the logarithm. -/
theorem expPt_logVec (x y : Hyperbolic V) : expPt x (logVec x y) = y := by
  apply vec_injective
  rw [vec_expPt, norm_logVec, push_logVec]
  by_cases hd : dist x y = 0
  · rw [ambLog, hd, zero_div, zero_smul, smul_zero, add_zero, Real.cosh_zero, one_smul,
      dist_eq_zero.mp hd]
  have hs : Real.sinh (dist x y) ≠ 0 := sinh_dist_ne hd
  rw [ambLog, smul_smul]
  have : Real.sinh (dist x y) / dist x y * (dist x y / Real.sinh (dist x y)) = 1 := by
    field_simp
  rw [this, one_smul]
  abel

/-! ### Lines -/

/-- The point at parameter `s` of the line through `x` with the unit tangent vector `u`. -/
noncomputable def linePt (x : Hyperbolic V) (u : ℝ × V) (s : ℝ) : Hyperbolic V :=
  ⟨(Real.cosh s • x.vec + Real.sinh s • u).2⟩

/-- The direction of the line at parameter `s`. -/
noncomputable def lineDir (x : Hyperbolic V) (u : ℝ × V) (s : ℝ) : ℝ × V :=
  Real.sinh s • x.vec + Real.cosh s • u

section Line

variable (x : Hyperbolic V) {u : ℝ × V} (hu : mink x.vec u = 0) (hu1 : mink u u = 1)

include hu hu1

theorem vec_linePt (s : ℝ) : (linePt x u s).vec = Real.cosh s • x.vec + Real.sinh s • u := by
  have h2 : mink (Real.cosh s • x.vec + Real.sinh s • u) x.vec = -Real.cosh s := by
    rw [mink_add_left, mink_smul_left, mink_smul_left, mink_vec_self, mink_comm, hu]
    ring
  have h1 : mink (Real.cosh s • x.vec + Real.sinh s • u)
      (Real.cosh s • x.vec + Real.sinh s • u) = -1 := by
    simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_vec_self,
      hu, mink_comm u x.vec, hu1]
    nlinarith [Real.cosh_sq s]
  exact vec_mk h1 (pos_of_mink_neg x h1 (by rw [h2]; linarith [Real.cosh_pos s]))

theorem linePt_zero : linePt x u 0 = x := by
  apply vec_injective
  rw [vec_linePt x hu hu1, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero]

theorem mink_linePt_lineDir (s : ℝ) : mink (linePt x u s).vec (lineDir x u s) = 0 := by
  rw [vec_linePt x hu hu1, lineDir]
  simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_vec_self,
    hu, mink_comm u x.vec, hu1]
  ring

theorem mink_lineDir_self (s : ℝ) : mink (lineDir x u s) (lineDir x u s) = 1 := by
  rw [lineDir]
  simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_vec_self,
    hu, mink_comm u x.vec, hu1]
  nlinarith [Real.cosh_sq s]

theorem mink_linePt_linePt (s s' : ℝ) :
    mink (linePt x u s).vec (linePt x u s').vec = -Real.cosh (s' - s) := by
  rw [vec_linePt x hu hu1, vec_linePt x hu hu1, Real.cosh_sub]
  simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_vec_self,
    hu, mink_comm u x.vec, hu1]
  ring

theorem dist_linePt (s s' : ℝ) : dist (linePt x u s) (linePt x u s') = |s' - s| := by
  rw [dist_eq, mink_linePt_linePt x hu hu1, neg_neg, ← Real.cosh_abs,
    Real.arcosh_cosh (abs_nonneg _)]

/-- The logarithm of a point of the line at another point of the line. -/
theorem ambLog_linePt (s s' : ℝ) :
    ambLog (linePt x u s) (linePt x u s') = (s' - s) • lineDir x u s := by
  have h1 : (linePt x u s').vec - Real.cosh (s' - s) • (linePt x u s).vec =
      Real.sinh (s' - s) • lineDir x u s := by
    rw [vec_linePt x hu hu1, vec_linePt x hu hu1, lineDir]
    have hc : Real.cosh s' =
        Real.cosh s * Real.cosh (s' - s) + Real.sinh s * Real.sinh (s' - s) := by
      rw [← Real.cosh_add]
      ring_nf
    have hs : Real.sinh s' =
        Real.sinh s * Real.cosh (s' - s) + Real.cosh s * Real.sinh (s' - s) := by
      rw [← Real.sinh_add]
      ring_nf
    rw [hc, hs]
    module
  rw [ambLog, dist_linePt x hu hu1, Real.cosh_abs, h1, smul_smul, abs_div_sinh_abs_mul_sinh]

theorem logVec_linePt (s s' : ℝ) :
    logVec (linePt x u s) (linePt x u s') = (s' - s) • pull (linePt x u s) (lineDir x u s) := by
  rw [logVec, ambLog_linePt x hu hu1, map_smul]

theorem logVec_linePt_base (s : ℝ) :
    logVec (linePt x u s) x = (0 - s) • pull (linePt x u s) (lineDir x u s) := by
  have h := logVec_linePt x hu hu1 s 0
  rwa [linePt_zero x hu hu1] at h

end Line

/-- The geodesic from `x` to a different point `y` is a line through `x`. -/
theorem exists_line (x y : Hyperbolic V) (hd : dist x y ≠ 0) :
    ∃ u : ℝ × V, mink x.vec u = 0 ∧ mink u u = 1 ∧ linePt x u (dist x y) = y ∧
      ambLog x y = dist x y • u ∧
      ∀ t : ℝ, 0 ≤ t → expPt x (t • logVec x y) = linePt x u (t * dist x y) := by
  have hs : Real.sinh (dist x y) ≠ 0 := sinh_dist_ne hd
  have hu : mink x.vec ((dist x y)⁻¹ • ambLog x y) = 0 := by
    rw [mink_smul_right, mink_vec_ambLog, mul_zero]
  have hu1 : mink ((dist x y)⁻¹ • ambLog x y) ((dist x y)⁻¹ • ambLog x y) = 1 := by
    rw [mink_smul_left, mink_smul_right, mink_ambLog_self]
    field_simp
  have hlog : ambLog x y = dist x y • (dist x y)⁻¹ • ambLog x y := by
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
  refine ⟨(dist x y)⁻¹ • ambLog x y, hu, hu1, ?_, hlog, fun t ht => ?_⟩
  · apply vec_injective
    rw [vec_linePt x hu hu1, ambLog, smul_smul, smul_smul]
    have : Real.sinh (dist x y) * (dist x y)⁻¹ * (dist x y / Real.sinh (dist x y)) = 1 := by
      field_simp
    rw [this, one_smul]
    abel
  · apply vec_injective
    have hn : ‖t • logVec x y‖ = t * dist x y := by
      rw [norm_smul, norm_logVec, Real.norm_of_nonneg ht]
    rw [vec_linePt x hu hu1, vec_expPt, hn, map_smul, push_logVec, smul_smul, smul_smul]
    have : Real.sinh (t * dist x y) / (t * dist x y) * t =
        Real.sinh (t * dist x y) * (dist x y)⁻¹ := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · field_simp
    rw [this]

/-! ### Parallel transport -/

/-- **Parallel transport in the ambient space**, along the geodesic from `x` to `y`:
`ξ ↦ ξ + (mink y ξ / (1 - mink x y)) (x + y)`. -/
noncomputable def ambTransport (x y : Hyperbolic V) : (ℝ × V) →ₗ[ℝ] (ℝ × V) where
  toFun ξ := ξ + (mink y.vec ξ / (1 - mink x.vec y.vec)) • (x.vec + y.vec)
  map_add' ξ η := by
    rw [mink_add_right, add_div, add_smul]
    abel
  map_smul' c ξ := by
    rw [mink_smul_right, RingHom.id_apply, mul_div_assoc]; module

theorem ambTransport_apply (x y : Hyperbolic V) (ξ : ℝ × V) :
    ambTransport x y ξ = ξ + (mink y.vec ξ / (1 - mink x.vec y.vec)) • (x.vec + y.vec) := rfl

theorem one_sub_mink_ne (x y : Hyperbolic V) : 1 - mink x.vec y.vec ≠ 0 := by
  have := mink_vec_le x y
  intro h
  linarith

/-- The transport of a tangent vector at `x` is tangent at `y`. -/
theorem mink_vec_ambTransport (x y : Hyperbolic V) (ξ : ℝ × V) :
    mink y.vec (ambTransport x y ξ) = 0 := by
  have h := one_sub_mink_ne x y
  rw [ambTransport_apply, mink_add_right, mink_smul_right, mink_add_right, mink_vec_self,
    mink_comm y.vec x.vec]
  field_simp
  ring

/-- The transport preserves the Minkowski form on tangent vectors at `x`. -/
theorem mink_ambTransport (x y : Hyperbolic V) {ξ η : ℝ × V} (hξ : mink x.vec ξ = 0)
    (hη : mink x.vec η = 0) : mink (ambTransport x y ξ) (ambTransport x y η) = mink ξ η := by
  have h := one_sub_mink_ne x y
  simp only [ambTransport_apply, mink_add_left, mink_add_right, mink_smul_left, mink_smul_right,
    mink_vec_self, mink_comm ξ x.vec, mink_comm ξ y.vec, mink_comm y.vec x.vec, hξ, hη]
  field_simp
  ring

theorem ambTransport_ambTransport (x y : Hyperbolic V) {ξ : ℝ × V} (hξ : mink x.vec ξ = 0) :
    ambTransport y x (ambTransport x y ξ) = ξ := by
  have h := one_sub_mink_ne x y
  have h1 : mink x.vec (ambTransport x y ξ) = -mink y.vec ξ := by
    rw [ambTransport_apply, mink_add_right, mink_smul_right, mink_add_right, mink_vec_self, hξ]
    field_simp
    ring
  rw [ambTransport_apply y x, h1, mink_comm y.vec x.vec, ambTransport_apply, add_comm y.vec x.vec,
    add_assoc, ← add_smul]
  have : mink y.vec ξ / (1 - mink x.vec y.vec) + -mink y.vec ξ / (1 - mink x.vec y.vec) = 0 := by
    ring
  rw [this, zero_smul, add_zero]

theorem ambTransport_self (x : Hyperbolic V) {ξ : ℝ × V} (hξ : mink x.vec ξ = 0) :
    ambTransport x x ξ = ξ := by
  rw [ambTransport_apply, hξ, zero_div, zero_smul, add_zero]

/-- The transport takes the logarithm of `y` at `x` to minus the logarithm of `x` at `y`. -/
theorem ambTransport_ambLog (x y : Hyperbolic V) :
    ambTransport x y (ambLog x y) = -ambLog y x := by
  have h1 : mink y.vec (ambLog x y) =
      dist x y / Real.sinh (dist x y) * (Real.cosh (dist x y) ^ 2 - 1) := by
    rw [ambLog, mink_smul_right, mink_sub_right, mink_smul_right, mink_vec_self,
      mink_comm y.vec x.vec, mink_vec_vec]
    ring
  have h2 : 1 + Real.cosh (dist x y) ≠ 0 := by
    have := Real.cosh_pos (dist x y)
    positivity
  rw [ambTransport_apply, h1, mink_vec_vec, sub_neg_eq_add]
  have h3 : dist x y / Real.sinh (dist x y) * (Real.cosh (dist x y) ^ 2 - 1) /
      (1 + Real.cosh (dist x y)) =
      dist x y / Real.sinh (dist x y) * (Real.cosh (dist x y) - 1) := by
    field_simp
    ring
  rw [h3, ambLog, ambLog, dist_comm y x]
  module

/-- **Parallel transport** along the geodesic from `x` to `y`, as an isometry of `V`. -/
noncomputable def transportMap (x y : Hyperbolic V) : V →ₗᵢ[ℝ] V where
  toLinearMap := (pull y) ∘ₗ (ambTransport x y) ∘ₗ (push x)
  norm_map' w := by
    have h : ‖pull y (ambTransport x y (push x w))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_pull_sq y (mink_vec_ambTransport x y _),
        mink_ambTransport x y (mink_vec_push x w) (mink_vec_push x w), mink_push,
        real_inner_self_eq_norm_sq]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem transportMap_apply (x y : Hyperbolic V) (w : V) :
    transportMap x y w = pull y (ambTransport x y (push x w)) := rfl

theorem push_transportMap (x y : Hyperbolic V) (w : V) :
    push y (transportMap x y w) = ambTransport x y (push x w) :=
  push_pull y (mink_vec_ambTransport x y _)

/-! ### Hyperbolic space as a geodesic space -/

/-- The logarithm at `y` of a point of the geodesic from `x` to `y`. -/
theorem logVec_expPt_right (x y : Hyperbolic V) {t : ℝ} (ht : 0 ≤ t) :
    logVec y (expPt x (t • logVec x y)) = (1 - t) • logVec y x := by
  by_cases hd : dist x y = 0
  · rw [dist_eq_zero.mp hd, logVec_self, smul_zero, expPt_zero, logVec_self, smul_zero]
  obtain ⟨u, hu, hu1, hy, -, hg⟩ := exists_line x y hd
  rw [hg t ht]
  have h1 := logVec_linePt x hu hu1 (dist x y) (t * dist x y)
  have h2 := logVec_linePt_base x hu hu1 (dist x y)
  rw [hy] at h1 h2
  rw [h1, h2, smul_smul]
  congr 1
  ring

/-- At a point of the geodesic from `x` to `y`, the logarithms of `x` and `y` are opposite. -/
theorem smul_logVec_expPt_add (x y : Hyperbolic V) {t : ℝ} (ht : 0 ≤ t) :
    t • logVec (expPt x (t • logVec x y)) y +
      (1 - t) • logVec (expPt x (t • logVec x y)) x = 0 := by
  by_cases hd : dist x y = 0
  · rw [dist_eq_zero.mp hd, logVec_self, smul_zero, expPt_zero, logVec_self, smul_zero,
      smul_zero, add_zero]
  obtain ⟨u, hu, hu1, hy, -, hg⟩ := exists_line x y hd
  rw [hg t ht]
  have h1 := logVec_linePt x hu hu1 (t * dist x y) (dist x y)
  have h2 := logVec_linePt_base x hu hu1 (t * dist x y)
  rw [hy] at h1
  rw [h1, h2, smul_smul, smul_smul, ← add_smul]
  have : t * (dist x y - t * dist x y) + (1 - t) * (0 - t * dist x y) = 0 := by ring
  rw [this, zero_smul]

theorem transportMap_logVec (x y : Hyperbolic V) :
    transportMap x y (logVec x y) = -logVec y x := by
  rw [transportMap_apply, push_logVec, ambTransport_ambLog, map_neg]
  rfl

theorem transportMap_transportMap (x y : Hyperbolic V) (w : V) :
    transportMap y x (transportMap x y w) = w := by
  rw [transportMap_apply, push_transportMap, ambTransport_ambTransport x y (mink_vec_push x w),
    pull_push]

theorem transportMap_self (x : Hyperbolic V) (w : V) : transportMap x x w = w := by
  rw [transportMap_apply, ambTransport_self x (mink_vec_push x w), pull_push]

/-- **Hyperbolic space is a geodesic space**, with the tangent space `V` at every point. -/
noncomputable instance geodesicSpace : GeodesicSpace (Hyperbolic V) (fun _ => V) where
  logMap := logVec
  geodesic x y t := expPt x (t • logVec x y)
  transport := transportMap
  laws := ⟨fun x y => norm_logVec x y,
    fun x y y' h => by rw [← expPt_logVec x y, ← expPt_logVec x y', h],
    fun x y t _ => logVec_expPt x _, fun x y t ht => logVec_expPt_right x y ht.1,
    fun x y t ht => smul_logVec_expPt_add x y ht.1, transportMap_logVec,
    transportMap_transportMap, transportMap_self⟩

/-- **The exponential map of hyperbolic space.** -/
noncomputable instance hasExpMap : HasExpMap (Hyperbolic V) (fun _ => V) where
  expMap := expPt
  logMap_expMap := logVec_expPt

theorem logMap_eq (x y : Hyperbolic V) : logMap x y = pull x (ambLog x y) := rfl

theorem geodesic_eq (x y : Hyperbolic V) (t : ℝ) :
    geodesic x y t = expPt x (t • logVec x y) := rfl

theorem transport_eq (x y : Hyperbolic V) (w : V) :
    transport x y w = pull y (ambTransport x y (push x w)) := rfl

theorem expMap_eq (x : Hyperbolic V) (w : V) : expMap x w = expPt x w := rfl

end Hyperbolic

end Lemmata.ConstantCurvature
