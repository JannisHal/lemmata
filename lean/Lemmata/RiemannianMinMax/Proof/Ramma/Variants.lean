module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Calibration

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian

noncomputable section Variants

/-- Enlarging both smoothness bounds by a cross term and a multiple of the
respective strong moduli costs at most a factor two outside the square root. -/
private theorem absorb {ξ μ ν u v a b c L : ℝ} (hξ : 1 ≤ ξ) (hμ : 0 < μ) (hν : 0 < ν)
    (hu : 0 < u) (hv : 0 < v) (hc : 0 ≤ c) (hμL : μ ≤ L) (hνL : ν ≤ L)
    (ha : a ≤ u+c+ξ*μ) (hb : b ≤ v+c+ξ*ν) :
    Real.sqrt (ξ*(a/μ+b/ν+ξ*L*c/(μ*ν)+ξ^2)) ≤
      2*Real.sqrt (ξ*(u/μ+v/ν+ξ*L*c/(μ*ν)+ξ^2)) := by
  have hL := hμ.trans_le hμL
  have h₀ := le_mul_of_one_le_left hL.le hξ
  have h₁ : a/μ ≤ u/μ + ξ*L*c/(μ*ν) + ξ := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha hν.le,mul_le_mul_of_nonneg_right (hνL.trans h₀) hc]
  have h₂ : b/ν ≤ v/ν + ξ*L*c/(μ*ν) + ξ := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hb hμ.le,mul_le_mul_of_nonneg_right (hμL.trans h₀) hc]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h₁,h₂,show 0 ≤ u/μ by positivity,show 0 ≤ v/ν by positivity,
    show 0 ≤ ξ*L*c/(μ*ν) by positivity,pow_le_pow_right₀ hξ (show 1 ≤ 2 by norm_num),hξ]

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}

private theorem adjusted [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) (ha : 0 < F.a.μ) (hb : 0 < F.b.μ)
    {γ η ε L u v : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hx : γ⁻¹ = shift ξ F.a.μ F.cross) (hy : η⁻¹ = shift ξ F.b.μ F.cross)
    (hμ : F.a.μ ≤ L) (hν : F.b.μ ≤ L) (hu : F.a.L ≤ L) (hv : F.b.L ≤ L) (hl : F.cross ≤ L)
    (hg : F.a.G ≤ 2*D*F.a.L) (hk : F.b.G ≤ 2*D*F.b.L)
    (hu₀ : 0 < u) (hv₀ : 0 < v) (hu' : F.a.L ≤ u+F.cross+ξ*F.a.μ) (hv' : F.b.L ≤ v+F.cross+ξ*F.b.μ)
    (hε : 0 < ε) {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X) : (
    let r := ramma A B F hγ hη ε s t
    let Λ := fixedLog A B F hγ hη
    let H := totalLog A B F hγ hη ε
    IsApproxSaddlePointOn A.X B.X F.f ε r.1.1 r.1.2 ∧
      (r.2:ℝ) ≤ 28800000 * ξ^3 * Real.sqrt (ξ * (u/F.a.μ + v/F.b.μ +
        ξ*L*F.cross/(F.a.μ*F.b.μ) + ξ^2)) * Λ * H^3) := by
  intro r Λ H
  obtain ⟨hgap,hcost⟩ := ramma_rate h ha hb hγ hη hx hy hμ hν hu hv hl hg hk hε hs ht
  refine ⟨hgap,hcost.trans ?_⟩
  have hΛ : 1 ≤ Λ := le_max_left ..
  have hH : 1 ≤ H := le_max_left ..
  have hξ := A.one
  have hm := absorb hξ ha hb hu₀ hv₀ h.nonneg hμ hν hu' hv'
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 14400000*ξ^3)) (zero_le_one.trans hΛ))
      (pow_nonneg (zero_le_one.trans hH) 3)).trans_eq (by ring)

/-- Keep the original within-slice constants under the square root, even
when calibration changes the projected descent step sizes. -/
theorem calibrated_rate [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (hD : 0 < D) (h : Regular A B (F.calibrate hD)) (ha : 0 < F.a.μ) (hb : 0 < F.b.μ)
    {γ η ε L : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hx : γ⁻¹ = shift ξ F.a.μ F.cross) (hy : η⁻¹ = shift ξ F.b.μ F.cross)
    (hμ : F.a.μ ≤ L) (hν : F.b.μ ≤ L) (hu : F.a.L ≤ L) (hv : F.b.L ≤ L) (hl : F.cross ≤ L)
    (hε : 0 < ε) {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X) : (
    let G := F.calibrate hD
    let r := ramma A B G hγ hη ε s t
    let Λ := fixedLog A B G hγ hη
    let H := totalLog A B G hγ hη ε
    IsApproxSaddlePointOn A.X B.X F.f ε r.1.1 r.1.2 ∧
      (r.2:ℝ) ≤ 28800000 * ξ^3 * Real.sqrt (ξ * (F.a.L/F.a.μ + F.b.L/F.b.μ +
        ξ*L*F.cross/(F.a.μ*F.b.μ) + ξ^2)) * Λ * H^3) := by
  have hξ := A.one
  have hc : 0 ≤ F.cross := h.nonneg
  refine adjusted h ha hb hγ hη hx hy hμ hν (max_le hu hl) (max_le hv hl) hl le_rfl le_rfl
    F.a.smooth F.b.smooth ?_ ?_ hε hs ht
  · have := F.a.smooth
    exact (max_le (le_add_of_nonneg_right hc) (le_add_of_nonneg_left this.le)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ ξ*F.a.μ))
  · have := F.b.smooth
    exact (max_le (le_add_of_nonneg_right hc) (le_add_of_nonneg_left this.le)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ ξ*F.b.μ))

private theorem shifted_scale {A : Domain M D ξ} {a : Scale} {c r L : ℝ} (hD : 0 < D)
    (hr : 0 < r) (hc : 0 ≤ c) (hl : c ≤ L) (hu : a.L ≤ L) (hμ : 0 ≤ a.μ) (hm : a.μ ≤ L) : (
    let b := shifted A (a.calibrate c hD) hr
    b.μ ≤ L+ξ*r⁻¹ ∧ b.L ≤ L+ξ*r⁻¹ ∧ b.L ≤ a.L+c+ξ*b.μ) := by
  have hξ := A.one
  have hh : zeta A.κ (2*D)/r ≤ ξ*r⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right A.zeta (inv_pos.mpr hr).le
  have hg := max_le (le_add_of_nonneg_right (a := a.L) hc) (le_add_of_nonneg_left a.smooth.le)
  exact ⟨add_le_add hm (le_mul_of_one_le_left (inv_pos.mpr hr).le hξ),add_le_add (max_le hu hl) hh,
    add_le_add hg (hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hμ) (zero_le_one.trans hξ)))⟩

/-- **Corollary 12.** A common bound for two nonnegative moduli. The scales
and hence the logarithms are those of the target-dependent regularized game. -/
theorem regularized_rate [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (hD : 0 < D) (h : Regular A B (F.calibrate hD)) (ha : 0 ≤ F.a.μ) (hb : 0 ≤ F.b.μ)
    {r γ η ε L : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hη : 0 < η) (hε : 0 < ε) (he : r⁻¹ = ε/(2*D^2))
    (hx : γ⁻¹ = shift ξ (F.a.μ+r⁻¹) F.cross) (hy : η⁻¹ = shift ξ (F.b.μ+r⁻¹) F.cross)
    (hμ : F.a.μ ≤ L) (hν : F.b.μ ≤ L) (hu : F.a.L ≤ L) (hv : F.b.L ≤ L) (hl : F.cross ≤ L)
    {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X) : (
    let G := (((F.calibrate hD).prox A hr s).swap.prox B hr t).swap
    let z := ramma A B G hγ hη (ε/2) s t
    let Λ := fixedLog A B G hγ hη
    let H := totalLog A B G hγ hη (ε/2)
    let δ := ε/(2*D^2)
    IsApproxSaddlePointOn A.X B.X F.f ε z.1.1 z.1.2 ∧
      (z.2:ℝ) ≤ 28800000 * ξ^3 * Real.sqrt (ξ * (F.a.L/(F.a.μ+δ) + F.b.L/(F.b.μ+δ) +
        ξ*(L+ξ*δ)*F.cross/((F.a.μ+δ)*(F.b.μ+δ)) + ξ^2)) * Λ * H^3) := by
  intro G z Λ H δ
  have hg : Regular A B G := ((h.prox hr (A.near hs)).swap.prox hr (B.near ht)).swap
  have h₁ : 0 < G.a.μ := add_pos_of_nonneg_of_pos ha (inv_pos.mpr hr)
  have h₂ : 0 < G.b.μ := add_pos_of_nonneg_of_pos hb (inv_pos.mpr hr)
  obtain ⟨ha',hu',hu''⟩ := shifted_scale (A := A) hD hr h.nonneg hl hu ha hμ
  obtain ⟨hb',hv',hv''⟩ := shifted_scale (A := B) hD hr h.nonneg hl hv hb hν
  have hξ := A.one
  have hc : G.cross ≤ L+ξ*r⁻¹ := hl.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨(regularized_run h ha hb hD hr hγ hη hε he hx hy hs ht).1,?_⟩
  rw [show δ = r⁻¹ from he.symm]
  exact (adjusted hg h₁ h₂ hγ hη hx hy ha' hb' hu' hv' hc
    (shifted_bound (A := A) (a := (F.calibrate hD).a) hr le_rfl)
    (shifted_bound (A := B) (a := (F.calibrate hD).b) hr le_rfl)
    F.a.smooth F.b.smooth hu'' hv'' (half_pos hε) hs ht).2

end Variants
end Lemmata.RiemannianMinMax.Ramma
