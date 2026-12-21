module

public import Lemmata.RiemannianStronglyConvexSets.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

/-!
# Strongly convex sets in an inner product space

Strong convexity of a set implies the scaling inequality with the same modulus; for closed
convex sets in a complete inner product space the converse holds as well. The converse rests on
the supporting balls: the scaling inequality at a maximizer `v` of `⟪w, ·⟫` says that the set
lies in the ball of radius `1 / (2 α)` that touches it at `v` with the outer normal `w`.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open scoped RealInnerProductSpace

/-- If `t A ≤ B` for every `t ∈ [0, 1)` and `B ≥ 0`, then `A ≤ B`. -/
theorem le_of_forall_lt_one {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ t → t < 1 → t * A ≤ B) : A ≤ B := by
  by_contra hlt
  rw [not_le] at hlt
  have hA : 0 < A := hB.trans_lt hlt
  have h1 := h ((A + B) / (2 * A)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have e : (A + B) / (2 * A) * A = (A + B) / 2 := by field_simp
  rw [e] at h1
  linarith

section Euclid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared norm of a convex combination. -/
theorem norm_combo_sq (a b : E) (t : ℝ) :
    ‖(1 - t) • a + t • b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- **Strong convexity gives the scaling inequality** with the same modulus. -/
theorem EuclidStronglyConvex.scaling {K : Set E} {α : ℝ} (hK : EuclidStronglyConvex K α)
    (hα : 0 ≤ α) : EuclidScaling K α := by
  intro w v hv hmax x hx
  have hB : 0 ≤ ⟪w, v - x⟫ := by rw [inner_sub_right]; linarith [hmax x hx]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  apply le_of_forall_lt_one hB
  intro t ht0 ht1
  have h1t : 0 < 1 - t := by linarith
  set ρ := α * (t * (1 - t)) * ‖x - v‖ ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg (mul_nonneg hα (mul_nonneg ht0 h1t.le)) (sq_nonneg _)
  have hz : ‖(ρ / ‖w‖) • w‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ0 hn.le), div_mul_cancel₀ _ hn.ne']
  have hle := hmax _ (hK x hx v hv t ⟨ht0, ht1.le⟩ _ hz)
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have e : ρ / ‖w‖ * ‖w‖ ^ 2 = (1 - t) * (t * (α * ‖w‖ * ‖v - x‖ ^ 2)) := by
    rw [hρ, norm_sub_rev x v]
    field_simp
  rw [e] at hle
  have key : (1 - t) * (t * (α * ‖w‖ * ‖v - x‖ ^ 2)) ≤ (1 - t) * ⟪w, v - x⟫ := by
    rw [inner_sub_right]
    linarith
  exact le_of_mul_le_mul_left key h1t

/-- **The supporting ball.** If `v ∈ K` maximizes `⟪w, ·⟫` with `w ≠ 0` and the scaling
inequality holds at `v` with `α > 0`, then `K` lies in the ball of radius `1 / (2 α)` around
`v - w / (2 α ‖w‖)`. -/
theorem supporting_ball {K : Set E} {α : ℝ} (hα : 0 < α) {w v : E} (hw : w ≠ 0)
    (h : ∀ x ∈ K, α * ‖w‖ * ‖v - x‖ ^ 2 ≤ ⟪w, v - x⟫) {k : E} (hk : k ∈ K) :
    ‖k - (v - (1 / (2 * α * ‖w‖)) • w)‖ ≤ 1 / (2 * α) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set s := 1 / (2 * α * ‖w‖) with hs
  have hs0 : 0 < s := by positivity
  have hk' := h k hk
  have e : k - (v - s • w) = (k - v) + s • w := by abel
  have hsq : ‖k - (v - s • w)‖ ^ 2 ≤ (1 / (2 * α)) ^ 2 := by
    rw [e, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs0.le, real_inner_smul_right]
    have hvk : ⟪k - v, w⟫ = -⟪w, v - k⟫ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [hvk, norm_sub_rev v k] at *
    have e2 : s * ‖w‖ = 1 / (2 * α) := by rw [hs]; field_simp
    -- ‖k - v‖² ≤ ⟪w, v - k⟫ / (α ‖w‖) = 2 s ⟪w, v - k⟫
    have h2 : ‖k - v‖ ^ 2 ≤ 2 * s * ⟪w, v - k⟫ := by
      have : α * ‖w‖ * (2 * s) = 1 := by rw [hs]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left hk' hs0.le]
    rw [e2]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **The scaling inequality gives strong convexity** for closed convex sets in a complete inner
product space, with the same modulus `α > 0`. -/
theorem EuclidScaling.stronglyConvex [CompleteSpace E] {K : Set E} {α : ℝ} (hK : EuclidScaling K α)
    (hα : 0 < α) (hconv : Convex ℝ K) (hclosed : IsClosed K) : EuclidStronglyConvex K α := by
  intro p hp q hq t ht z hz
  by_contra hout
  set y := (1 - t) • p + t • q + z with hy
  obtain ⟨v, hv, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex ⟨p, hp⟩ hclosed.isComplete hconv y
  have hvi := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hmin
  set w := y - v with hwdef
  have hw : w ≠ 0 := by
    intro h0
    apply hout
    rw [sub_eq_zero] at h0
    rw [h0]
    exact hv
  have hmax : ∀ k ∈ K, ⟪w, k⟫ ≤ ⟪w, v⟫ := fun k hk => by
    have := hvi k hk
    rw [inner_sub_right] at this
    linarith
  set R := 1 / (2 * α) with hR
  set c := v - (1 / (2 * α * ‖w‖)) • w with hc
  have hball : ∀ k ∈ K, ‖k - c‖ ≤ R := fun k hk => supporting_ball hα hw (hK w v hv hmax) hk
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hR0 : 0 < R := by positivity
  -- the point `y` lies outside the supporting ball
  have hyc : ‖y - c‖ = ‖w‖ + R := by
    have e : y - c = (1 + 1 / (2 * α * ‖w‖)) • w := by rw [hc, hwdef]; module
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hR]; field_simp
  -- but strong convexity of the ball keeps it inside
  have hpc := hball p hp
  have hqc := hball q hq
  have hpq : ‖p - q‖ ≤ 2 * R := by
    calc ‖p - q‖ = ‖(p - c) - (q - c)‖ := by congr 1; abel
      _ ≤ ‖p - c‖ + ‖q - c‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  set a := t * (1 - t) * ‖p - q‖ ^ 2 with ha
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg ht.1 ht1) (sq_nonneg _)
  have haR : a ≤ R ^ 2 := by
    have h4 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have h5 : ‖p - q‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpq 2
    nlinarith [mul_le_mul h4 h5 (sq_nonneg _) (by norm_num)]
  have hαR : 2 * α * R = 1 := by rw [hR]; field_simp
  have hm : ‖(1 - t) • p + t • q - c‖ ≤ R - α * a := by
    have e : (1 - t) • p + t • q - c = (1 - t) • (p - c) + t • (q - c) := by module
    have hsq : ‖(1 - t) • p + t • q - c‖ ^ 2 ≤ (R - α * a) ^ 2 := by
      rw [e, norm_combo_sq, show p - c - (q - c) = p - q by abel]
      have h6 : (1 - t) * ‖p - c‖ ^ 2 ≤ (1 - t) * R ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpc 2) ht1
      have h7 : t * ‖q - c‖ ^ 2 ≤ t * R ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqc 2) ht.1
      nlinarith [sq_nonneg (α * a)]
    have h8 : 0 ≤ R - α * a := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) h8 two_ne_zero).mp hsq
  have hz' : ‖z‖ ≤ α * a := by rw [ha]; linarith [hz]
  have : ‖y - c‖ ≤ R := by
    calc ‖y - c‖ = ‖((1 - t) • p + t • q - c) + z‖ := by rw [hy]; congr 1; abel
      _ ≤ ‖(1 - t) • p + t • q - c‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R := by linarith
  linarith

/-- **Proposition 3.1** for closed convex sets of a complete inner product space: strong
convexity and the scaling inequality are equivalent, with the same modulus `α > 0`. -/
theorem euclid_equiv [CompleteSpace E] {K : Set E} {α : ℝ} (hα : 0 < α) (hconv : Convex ℝ K)
    (hclosed : IsClosed K) : EuclidStronglyConvex K α ↔ EuclidScaling K α :=
  ⟨fun h => h.scaling hα.le, fun h => h.stronglyConvex hα hconv hclosed⟩

end Euclid

end Lemmata.RiemannianStronglyConvexSets
