module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Scaling

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian

noncomputable section Rates

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}

/-- The ceiling and the nonempty horizon cost at most one extra outer call. -/
theorem weak_rounds_bound {γ Δ ε L : ℝ} (hγ : 0 < γ) (hΔ : 0 ≤ Δ) (hε : 0 < ε) (hL : γ⁻¹ ≤ 3*L) :
    (weakRounds γ Δ ε:ℝ) ≤ 1 + 72*L*Δ/ε^2 := by
  have hL₀ : 0 < L := by linarith only [hL,inv_pos.mpr hγ]
  unfold weakRounds
  rw [Nat.cast_max,Nat.cast_one,add_comm]
  refine max_le (le_add_of_nonneg_left (by positivity)) (ceil_bound (by positivity) ?_)
  rw [← div_div, div_eq_mul_inv (24*Δ)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hL hΔ]

/-- Logs in the weak method: all accuracy-dependent logs come from one primal call. -/
def weakLog (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (ρ ε : ℝ) :=
  max 1 (primalLog A B F hγ hη (weakTolerance γ ρ ε))

/-- **Theorem 10, corrected shifts and tolerances.** Explicit combined query
bound saving a factor `ξ` by controlling the trial penalties separately. Neither
rescaling the spaces nor ordering the strong convexity parameters is necessary. -/
theorem ramma_rate [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) (ha : 0 < F.a.μ) (hb : 0 < F.b.μ)
    {γ η ε L : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hx : γ⁻¹ = shift ξ F.a.μ F.cross) (hy : η⁻¹ = shift ξ F.b.μ F.cross)
    (hμ : F.a.μ ≤ L) (hν : F.b.μ ≤ L) (hu : F.a.L ≤ L) (hv : F.b.L ≤ L) (hl : F.cross ≤ L)
    (hg : F.a.G ≤ 2*D*F.a.L) (hk : F.b.G ≤ 2*D*F.b.L)
    (hε : 0 < ε) {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X) : (
    let r := ramma A B F hγ hη ε s t
    let Λ := fixedLog A B F hγ hη
    let H := totalLog A B F hγ hη ε
    IsApproxSaddlePointOn A.X B.X F.f ε r.1.1 r.1.2 ∧
      (r.2:ℝ) ≤ 14400000 * ξ^3 * Real.sqrt (ξ * (F.a.L/F.a.μ + F.b.L/F.b.μ +
        ξ*L*F.cross/(F.a.μ*F.b.μ) + ξ^2)) * Λ * H^3) := by
  intro r Λ H
  have hξ := A.one
  have hw : 4*F.cross^2 ≤ (F.a.μ+γ⁻¹)*(F.b.μ+η⁻¹) := by
    rw [hx,hy]
    exact (ramma_corrected_shift (zero_le_one.trans hξ) ha hb h.nonneg).2.2.1
  have hr := ramma_spec h ha hb hγ hη hw hε hs ht
  refine ⟨hr.1,?_⟩
  have he : r.2 = total A B F hγ hη ε := hr.2
  rw [he]
  apply (total_bound hγ hη ε ha hb (trial_penalty (shifted_bound hγ hg))
    (trial_penalty (shifted_bound hη hk)) (trial_penalty hk)).trans
  have hwid := strong_width A B hγ hη ha hb h.nonneg hx hy hμ hν hu hv hl
  have hm := Real.sqrt_le_sqrt hwid
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 400),
    show Real.sqrt 400 = 20 by rw [show (400:ℝ) = 20^2 by norm_num, Real.sqrt_sq (by norm_num)]] at hm
  have hΛ : 1 ≤ Λ := le_max_left ..
  have hH : 1 ≤ H := le_max_left ..
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 240000*3*ξ^3)) (zero_le_one.trans hΛ))
      (pow_nonneg (zero_le_one.trans hH) 3)
  exact hp.trans_eq (by unfold strongSize; ring)

/-- **Theorem 13, residual version.** Every subroutine is included in the query
count. Uniform selection among the pre-update indices would have success fraction
at least two thirds. The path itself makes no random choices. -/
theorem weak_rate [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) {ρ : ℝ} (ha : F.a.μ = -ρ) (hr : ρ ≤ F.a.L) (hb : 0 < F.b.μ)
    {γ η Δ ε L : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hx : γ⁻¹ = 3*max F.a.L F.cross) (hy : η⁻¹ = shift ξ F.b.μ F.cross)
    (hu : F.a.L ≤ L) (hv : F.b.L ≤ L) (hl : F.cross ≤ L)
    (hg : F.a.G ≤ 2*D*F.a.L) (hk : F.b.G ≤ 2*D*F.b.L)
    (hε : 0 < ε) {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X)
    (hΔ : ∀ x ∈ A.X, upperValue B.X F.f s - upperValue B.X F.f x ≤ Δ) : (
    let n := weakRounds γ Δ ε
    let r := weakPath A B F hγ hη ρ ε s t
    let x := fun k => (r k).1
    let Λ := fixedLog A B F hγ hη
    let H := weakLog A B F hγ hη ρ ε
    0 < n ∧ ((r n).2:ℝ) ≤ (1 + 72*L*Δ/ε^2) * (1392000*ξ^3*Real.sqrt (ξ+L/F.b.μ)*Λ*H^2) ∧
      ∃ p : ℕ → M, (∀ k < n, IsProximalPoint A.X (upperValue B.X F.f) γ (x k) (p k)) ∧
        3 * ((Finset.range n).filter (fun k => ε < ‖-(γ⁻¹ • logMap (x k) (p k))‖)).card ≤ n) := by
  intro n r x Λ H
  have hξ := A.one
  have hdec := weak_shift F.a.smooth h.nonneg hr hb hξ
  have hν : 0 < γ⁻¹-ρ := by rw [hx]; exact hdec.2.2.1
  have hw : 4*F.cross^2 ≤ (-ρ+γ⁻¹)*(F.b.μ+η⁻¹) := by rw [hx,hy]; exact hdec.2.2.2
  have hrun := weakPath_spec h ha hb hγ hη hν hw hε hs ht hΔ
  refine ⟨hrun.1,?_,hrun.2.2.2⟩
  have he : (r n).2 = weakCost A B F hγ hη ρ Δ ε := hrun.2.1
  rw [he,weakCost,Nat.cast_mul]
  have hΔ₀ : 0 ≤ Δ := by simpa only [sub_self] using hΔ s hs
  have hL := F.a.smooth.trans_le hu
  have hL' := hx.le.trans (mul_le_mul_of_nonneg_left (max_le hu hl) (by norm_num : (0:ℝ) ≤ 3))
  apply mul_le_mul (weak_rounds_bound hγ hΔ₀ hε hL') _ (by positivity) (by positivity)
  have hΛ : 1 ≤ Λ := le_max_left ..
  have hH : 1 ≤ H := le_max_left ..
  have hμ : 0 < F.a.μ + γ⁻¹ := by rw [ha]; linarith only [hν]
  apply (primal_bound hγ hη hμ hb (trial_penalty (shifted_bound hγ hg))
    (trial_penalty (shifted_bound hη hk)) hH (le_max_right ..)).trans
  have hm := Real.sqrt_le_sqrt (weak_width A B hγ hη ha hr hb h.nonneg hx hy hv hl)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 64*ξ^2),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64),
    Real.sqrt_sq (by positivity),
    show Real.sqrt 64 = 8 by rw [show (64:ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num)]] at hm
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 58000*3*ξ^2)) (zero_le_one.trans hΛ)) (sq_nonneg H)
  exact hp.trans_eq (by ring)

end Rates
end Lemmata.RiemannianMinMax.Ramma
