module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Total

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian

noncomputable section Scaling

/-- The factor two in the maximum repairs the weak-coupling check. -/
def shift (ξ μ c : ℝ) := 9*ξ*μ + max (2*c) μ

theorem shift_bounds {ξ μ c : ℝ} (hξ : 1 ≤ ξ) (hμ : 0 < μ) (hc : 0 ≤ c) :
    9*ξ*μ ≤ shift ξ μ c ∧ shift ξ μ c ≤ 10*ξ*μ + 2*c := by
  have h := le_mul_of_one_le_left hμ.le hξ
  unfold shift
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rcases le_total (2*c) μ with ht|ht
  · rw [max_eq_right ht]; linarith
  · rw [max_eq_left ht]; linarith

theorem condition_eq {γ μ c ξ : ℝ} (hξ : 1 ≤ ξ) (hγ : 0 < γ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (he : γ⁻¹ = shift ξ μ c) : condition γ μ ξ = γ⁻¹/μ := by
  unfold condition
  rw [(riemaconSCCondition_cap hγ hξ hμ).2,show riemaconSCCondition γ μ = γ⁻¹/μ by
    unfold riemaconSCCondition; field_simp]
  exact max_eq_left ((le_div_iff₀ hμ).mpr ((shift_bounds hξ hμ hc).1.trans_eq he.symm))

/-- The expression under the square root after removing the fourth power of ξ. -/
def strongSize (ξ μ ν u v c L : ℝ) := ξ * (u/μ + v/ν + ξ*L*c/(μ*ν) + ξ^2)

private theorem polynomial {ξ μ ν u v c L p q : ℝ} (hξ : 1 ≤ ξ) (hμ : 0 < μ) (hν : 0 < ν)
    (hu : 0 < u) (hv : 0 < v) (hc : 0 ≤ c) (hμL : μ ≤ L) (hνL : ν ≤ L)
    (huL : u ≤ L) (hvL : v ≤ L) (hcL : c ≤ L)
    (hp : 0 < p) (hq : 0 < q) (h₁ : p ≤ 10*ξ*μ + 2*c) (h₂ : q ≤ 10*ξ*ν + 2*c) :
    p/μ * (q/ν) * (ξ + (u/p+ξ) + (v/q+ξ)) ≤ 400*strongSize ξ μ ν u v c L := by
  have hL := hμ.trans_le hμL
  have hmul := mul_le_mul h₁ h₂ hq.le (by positivity)
  have hprod : p*q ≤ 100*ξ^2*μ*ν + 44*ξ*L*c := by
    have hl := le_mul_of_one_le_left hL.le hξ
    linarith only [hmul,mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ ξ*c),
      mul_le_mul_of_nonneg_right hνL (by positivity : 0 ≤ ξ*c),
      mul_le_mul_of_nonneg_right (hcL.trans hl) hc]
  have hxu : q*u ≤ 10*ξ*ν*u + 2*ξ^2*L*c := by
    have hh := huL.trans (le_mul_of_one_le_left hL.le (one_le_pow₀ (n := 2) hξ))
    linarith only [mul_le_mul_of_nonneg_right h₂ hu.le,mul_le_mul_of_nonneg_right hh hc]
  have hyv : p*v ≤ 10*ξ*μ*v + 2*ξ^2*L*c := by
    have hh := hvL.trans (le_mul_of_one_le_left hL.le (one_le_pow₀ (n := 2) hξ))
    linarith only [mul_le_mul_of_nonneg_right h₁ hv.le,mul_le_mul_of_nonneg_right hh hc]
  have he : p/μ*(q/ν)*(ξ+(u/p+ξ)+(v/q+ξ)) = (3*ξ*(p*q)+q*u+p*v)/(μ*ν) := by field_simp; ring
  rw [he,div_le_iff₀ (by positivity),show 400*strongSize ξ μ ν u v c L * (μ*ν) =
    400*(ξ*ν*u+ξ*μ*v+ξ^2*L*c+ξ^3*μ*ν) by unfold strongSize; field_simp]
  linarith only [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ ξ), hxu, hyv,
    show 0 ≤ ξ*ν*u by positivity,show 0 ≤ ξ*μ*v by positivity,
    show 0 ≤ ξ^2*L*c by positivity,show 0 ≤ ξ^3*μ*ν by positivity]

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

private theorem shifted_ratio (A : Domain M D ξ) {a : Scale} {γ : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a.μ) :
    (shifted A a hγ).ratio ≤ a.L/γ⁻¹ + ξ := by
  have hL := a.smooth
  have hz := zeta_pos A.κ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) A.nonneg)
  dsimp only [shifted,Scale.ratio]
  apply (div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hγ)
    (le_add_of_nonneg_left ha)).trans
  rw [add_div,div_div,mul_inv_cancel₀ hγ.ne',div_one]
  exact add_le_add_right A.zeta _

/-- No ordering between the two strong convexity moduli or equality of the
smoothness constants is needed in this reduction. -/
theorem strong_width (A : Domain M D ξ) (B : Domain N D ξ) {γ η L : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (ha : 0 < F.a.μ) (hb : 0 < F.b.μ) (hc : 0 ≤ F.cross)
    (hx : γ⁻¹ = shift ξ F.a.μ F.cross) (hy : η⁻¹ = shift ξ F.b.μ F.cross)
    (hμ : F.a.μ ≤ L) (hν : F.b.μ ≤ L) (hu : F.a.L ≤ L) (hv : F.b.L ≤ L) (hl : F.cross ≤ L) :
    condition γ F.a.μ ξ * condition η F.b.μ ξ * innerWidth A B F hγ hη ≤
      400*strongSize ξ F.a.μ F.b.μ F.a.L F.b.L F.cross L := by
  rw [condition_eq A.one hγ ha hc hx,condition_eq A.one hη hb hc hy]
  have hh := add_le_add (add_le_add_right (shifted_ratio A hγ ha.le) ξ) (shifted_ratio B hη hb.le)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (polynomial A.one ha hb F.a.smooth F.b.smooth hc hμ hν hu hv hl (inv_pos.mpr hγ) (inv_pos.mpr hη)
      (hx.le.trans (shift_bounds A.one ha hc).2) (hy.le.trans (shift_bounds A.one hb hc).2))

private theorem weak_ratio (A : Domain M D ξ) {a : Scale} {γ ρ c : ℝ} (hγ : 0 < γ)
    (ha : a.μ = -ρ) (hr : ρ ≤ a.L) (he : γ⁻¹ = 3*max a.L c) : (shifted A a hγ).ratio ≤ 2*ξ := by
  have hL := a.smooth
  have hξ := A.one
  have hd : 3*a.L ≤ γ⁻¹ := by linarith only [he,le_max_left a.L c]
  have hm : 0 < a.μ + γ⁻¹ := by linarith only [ha,hr,hL,hd]
  dsimp only [Scale.ratio,shifted]
  rw [div_le_iff₀ hm,div_eq_mul_inv]
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_left hd (zero_le_one.trans hξ),
    mul_le_mul_of_nonneg_left hr (zero_le_one.trans hξ),le_mul_of_one_le_left hL.le hξ,
    mul_le_mul_of_nonneg_right A.zeta (inv_pos.mpr hγ).le]

theorem weak_width (A : Domain M D ξ) (B : Domain N D ξ) {γ η L ρ : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (ha : F.a.μ = -ρ) (hr : ρ ≤ F.a.L) (hb : 0 < F.b.μ) (hc : 0 ≤ F.cross)
    (hx : γ⁻¹ = 3*max F.a.L F.cross) (hy : η⁻¹ = shift ξ F.b.μ F.cross)
    (hv : F.b.L ≤ L) (hl : F.cross ≤ L) :
    ξ * condition η F.b.μ ξ * innerWidth A B F hγ hη ≤ 64*ξ^2*(ξ + L/F.b.μ) := by
  have hξ := A.one
  have hL := F.b.smooth.trans_le hv
  have hh := add_le_add (add_le_add_right (weak_ratio A hγ ha hr hx) ξ) (shifted_ratio B hη hb.le)
  rw [condition_eq hξ hη hb hc hy]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ξ * (η⁻¹/F.b.μ))).trans
  have hτ := hy.le.trans (shift_bounds hξ hb hc).2
  rw [show ξ * (η⁻¹/F.b.μ) * (ξ + 2*ξ + (F.b.L/η⁻¹ + ξ)) =
      ξ/F.b.μ * (4*ξ*η⁻¹+F.b.L) by field_simp; ring,
    show 64*ξ^2*(ξ+L/F.b.μ) = ξ/F.b.μ * (64*ξ^2*F.b.μ+64*ξ*L) by field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hτ (zero_le_one.trans hξ),
    mul_le_mul_of_nonneg_left hl (zero_le_one.trans hξ),hv,le_mul_of_one_le_left hL.le hξ,
    show 0 ≤ ξ^2*F.b.μ by positivity,show 0 ≤ ξ*L by positivity]

end Scaling
end Lemmata.RiemannianMinMax.Ramma
