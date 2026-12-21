module

public import Lemmata.RiemannianMinMax.Proof.Ramma.WeakRun

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

noncomputable section LeafBounds

/-- The nonnegative ceiling is essential when a logarithm is negative. -/
theorem ceil_bound {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) : (⌈x⌉₊ : ℝ) ≤ y+1 :=
  (Nat.cast_le.mpr (Nat.ceil_le_ceil h)).trans (Nat.ceil_lt_add_one hy).le

def mirrorLog (γ D ε : ℝ) := Real.logb 2 (2*D^2/(γ*ε))

def alternatingLog (D w B ε : ℝ) := Real.logb 2 (max (w^2) (w^2)⁻¹ * (2*D^2) / (ε/(2*B))^2)

def Scale.ratio (a : Scale) := a.L/a.μ

theorem Scale.ratio_pos {a : Scale} (h : 0 < a.μ) : 0 < a.ratio := div_pos a.smooth h

theorem condition_ge {ξ γ μ : ℝ} (hξ : 1 ≤ ξ) (hγ : 0 < γ) (hμ : 0 < μ) :
    9*ξ ≤ condition γ μ ξ := by
  unfold condition
  rw [(riemaconSCCondition_cap hγ hξ hμ).2]; exact le_max_right ..

theorem rounds_bound {ξ γ μ D ε H : ℝ} (hξ : 1 ≤ ξ) (hγ : 0 < γ) (hμ : 0 < μ) (hH : 1 ≤ H)
    (hl : mirrorLog γ D ε ≤ H) :
    ((rounds γ μ ξ D ε:ℝ)+1) ≤ 4 * Real.sqrt (ξ*condition γ μ ξ) * H := by
  let r := Real.sqrt (ξ*condition γ μ ξ)
  have hk : 1 ≤ condition γ μ ξ := by linarith only [hξ,condition_ge hξ hγ hμ]
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hξ hk)
  have he : 1 ≤ r*H := one_le_mul_of_one_le_of_one_le hr hH
  have hh : mirrorLog γ D ε / factor γ μ ξ ≤ 2*r*H := by
    rw [factor,riemaconSCGrowth,div_inv_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hc := ceil_bound (by linarith only [he]) hh
  change (⌈mirrorLog γ D ε / factor γ μ ξ⌉₊:ℝ)+1 ≤ 4*r*H
  linarith only [hc,he]

theorem alternating_bound {D w B ε H : ℝ} (hH : 1 ≤ H) (hl : alternatingLog D w B ε ≤ H) :
    (alternating D w B ε:ℝ) ≤ 2*H :=
  (ceil_bound (zero_le_one.trans hH) hl).trans (by linarith)

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {D ξ : ℝ} {A : Domain M D ξ} {a : Scale}

def responseLog (A : Domain M D ξ) (a : Scale) (ε : ℝ) :=
  let P := plan A a
  max (mirrorLog a.L⁻¹ D ε) (Real.log (P.Z/(2*P.s)*D^2/tolerance a.L⁻¹ a.μ ξ ε))

def blockLog (A : Domain M D ξ) (a : Scale) :=
  let P := plan A a
  Real.log (P.Z/(2*P.s)/(riemaconDelta (blockSize ξ a)/(78*P.γ)))

theorem Domain.zeta (A : Domain M D ξ) : Lemmata.Riemannian.zeta A.κ (2*D) ≤ ξ := by
  have h := A.penalty
  unfold riemaconPenalty at h
  linarith only [h,A.one]

/-- A sufficient criterion to absorb the gradient-dependent trial radius into ξ.
The exact counts have no such restriction. -/
theorem plan_radius {A : Domain M D ξ} {a : Scale} (h : a.G ≤ 2*D*a.L) : (plan A a).R ≤ 2*D ∧ (plan A a).Z ≤ ξ := by
  have hD := A.nonneg
  have hL := a.smooth
  have hz := one_le_zeta A.κ (show 0 ≤ 2*D by positivity)
  have hR : (plan A a).R ≤ 2*D := by
    change (a.L + zeta A.κ (2*D)/a.L⁻¹)⁻¹ * (a.G+2*D/a.L⁻¹) ≤ 2*D
    rw [← div_eq_inv_mul,div_inv_eq_mul,div_inv_eq_mul,div_le_iff₀ (by positivity)]
    nlinarith only [h,mul_le_mul_of_nonneg_right hz (mul_nonneg hD hL.le)]
  exact ⟨hR,(zeta_mono _ (plan_pos A a).2.1 hR).trans A.zeta⟩

/-- The denominator of the projected step pays for the curvature of its
trial displacement. The resulting constant does not grow with `ξ`. -/
theorem trial_penalty {A : Domain M D ξ} {a : Scale} (h : a.G ≤ 2*D*a.L) :
    (plan A a).Z ≤ 3 := by
  have hD := A.nonneg
  have hL := a.smooth
  have hz := le_zeta A.κ (by positivity : 0 ≤ 2*D)
  have hz' := zeta_pos A.κ (by positivity : 0 ≤ 2*D)
  apply (zeta_le A.κ (plan_pos A a).2.1).trans
  suffices (plan A a).R * Real.sqrt (-A.κ) ≤ 2 by linarith only [this]
  change ((a.L + zeta A.κ (2*D)/a.L⁻¹)⁻¹ * (a.G+2*D/a.L⁻¹)) * _ ≤ _
  rw [← div_eq_inv_mul,div_inv_eq_mul,div_inv_eq_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (-A.κ)),
    mul_le_mul_of_nonneg_right hz hL.le,hL]

theorem shifted_bound {A : Domain M D ξ} {a : Scale} {γ : ℝ} (hγ : 0 < γ) (h : a.G ≤ 2*D*a.L) :
    (shifted A a hγ).G ≤ 2*D*(shifted A a hγ).L := by
  have hD := A.nonneg
  have hz := one_le_zeta A.κ (show 0 ≤ 2*D by positivity)
  dsimp only [shifted]
  rw [mul_add]
  apply add_le_add h
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hz) hγ.le

theorem plan_one (A : Domain M D ξ) (a : Scale) : 1 ≤ (plan A a).Z :=
  one_le_zeta A.κ (plan_pos A a).2.1

theorem steps_bound {r H Z : ℝ} (hR : (plan A a).Z ≤ Z) (hH : 1 ≤ H) (hl : Real.log r ≤ H) :
    ((plan A a).steps r:ℝ) ≤ 4*Z*ξ*H := by
  let P := plan A a
  have hZ := (plan_one A a).trans hR
  obtain ⟨hs,_,hz⟩ := plan_pos A a
  have hL := a.smooth
  have hγ : 0 < P.γ := inv_pos.mpr hL
  have hξ := A.one
  have hD := A.nonneg
  have hz' := zeta_pos A.κ (show 0 ≤ 2*D by positivity)
  have he : (P.s * P.γ⁻¹ / P.Z)⁻¹ = P.Z * (1+zeta A.κ (2*D)) := by
    rw [inv_div,div_eq_mul_inv]
    congr 1
    change ((a.L + zeta A.κ (2*D)/a.L⁻¹)⁻¹ * (a.L⁻¹)⁻¹)⁻¹ = _
    rw [inv_inv,div_inv_eq_mul,← one_add_mul]
    field_simp
  have hb : Real.log r / (P.s * P.γ⁻¹ / P.Z) ≤ 2*Z*ξ*H := by
    rw [div_eq_mul_inv,he,mul_comm]
    have hp : 0 ≤ P.Z := hz.le
    apply le_trans (b := Z*(2*ξ)*H)
    · exact mul_le_mul_of_nonneg_left hl (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hR (by linarith only [A.zeta,hξ])
          (by positivity) (by positivity)) (by linarith only [hH]))
    · exact le_of_eq (by ring)
  have ho : 1 ≤ Z*ξ*H := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hZ hξ) hH
  have hc := ceil_bound (by linarith only [ho]) hb
  change (↑(⌈Real.log r / (P.s * P.γ⁻¹ / P.Z)⌉₊ + 1):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hc,ho]

theorem response_bound {A : Domain M D ξ} {a : Scale} {ε H Z : ℝ} (ha : 0 < a.μ)
    (hR : (plan A a).Z ≤ Z) (hH : 1 ≤ H) (hl : responseLog A a ε ≤ H) :
    (responseCost A a ε:ℝ) ≤ 32*Z*ξ * Real.sqrt (ξ*condition a.L⁻¹ a.μ ξ)*H^2 := by
  obtain ⟨hr,hs⟩ := max_le_iff.mp hl
  have hb := rounds_bound A.one (inv_pos.mpr a.smooth) ha hH hr
  have ht := steps_bound hR hH hs
  simp only [responseCost,Plan.absSteps,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have hξ := A.one
  exact (mul_le_mul hb (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)).trans_eq (by ring)

theorem four_bound {H U Z : ℝ} (ha : 0 < a.μ) (hR : (plan A a).Z ≤ Z) (hH : 1 ≤ H)
    (hl : blockLog A a ≤ H) (hU : 1 ≤ U) (hu : a.ratio ≤ U) :
    (fourCost A a:ℝ) ≤ 3600*Z*ξ^2*Real.sqrt U*H := by
  have hs := steps_bound hR hH hl
  have hZ := (plan_one A a).trans hR
  have hξ := A.one
  have hL := a.smooth
  have hr := Real.one_le_sqrt.mpr hU
  have h₀ : 1 ≤ ξ * Real.sqrt U := one_le_mul_of_one_le_of_one_le hξ hr
  have hm : (blockSize ξ a:ℝ)+1 ≤ 100*ξ*Real.sqrt U := by
    have hb : Real.sqrt (8320*ξ^2/(a.L⁻¹*a.μ)) ≤ 98*ξ*Real.sqrt U := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by linarith only [hU])]
      have hh := mul_le_mul_of_nonneg_left hu (sq_nonneg ξ)
      rw [show 8320*ξ^2/(a.L⁻¹*a.μ) = 8320 * (ξ^2 * a.ratio) by unfold Scale.ratio; field_simp]
      nlinarith only [hh,mul_nonneg (sq_nonneg ξ) (zero_le_one.trans hU)]
    unfold blockSize
    linarith only [ceil_bound (by positivity) hb,h₀]
  have ho : 1 ≤ Z*ξ*H := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hZ hξ) hH
  have hn : 1 + ((plan A a).relSteps (blockSize ξ a):ℝ)*2 ≤ 9*Z*ξ*H := by
    unfold Plan.relSteps
    linarith only [hs,ho]
  simp only [fourCost,blockCost,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hm hn (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end LeafBounds
end Lemmata.RiemannianMinMax.Ramma
