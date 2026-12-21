module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Cost

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian

noncomputable section Profile

/-- The two regularized condition numbers enter additively. -/
def width (ξ : ℝ) (a b : Scale) := ξ + a.ratio + b.ratio

theorem width_spec {ξ : ℝ} {a b : Scale} (hξ : 1 ≤ ξ) (ha : 0 < a.μ) (hb : 0 < b.μ) :
    1 ≤ width ξ a b ∧ ξ ≤ width ξ a b ∧ a.ratio ≤ width ξ a b ∧ b.ratio ≤ width ξ a b := by
  have h₁ := Scale.ratio_pos ha
  have h₂ := Scale.ratio_pos hb
  unfold width
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

/-- A bound for the innermost calls with explicit separation of the two kinds of
logs: the relative block logs do not depend on the requested saddle accuracy. -/
theorem alternatingCost_bound {A : Domain M D ξ} {B : Domain N D ξ} {a b : Scale} {Λ H ε Z U : ℝ}
    (ha : 0 < a.μ) (hb : 0 < b.μ) (hU : 1 ≤ U) (hu : a.ratio ≤ U) (hv : b.ratio ≤ U)
    (hr : (plan A a).Z ≤ Z) (hs : (plan B b).Z ≤ Z) (hΛ : 1 ≤ Λ) (hH : 1 ≤ H)
    (hl : max (blockLog A a) (blockLog B b) ≤ Λ)
    (hε : alternatingLog D (Real.sqrt (b.μ/a.μ)) (max a.G b.G) ε ≤ H) :
    (alternatingCost A B a b ε:ℝ) ≤ 14400*Z*ξ^2*Real.sqrt U*Λ*H := by
  have hξ := A.one
  have hx := four_bound ha hr hΛ (max_le_iff.mp hl).1 hU hu
  have hy := four_bound hb hs hΛ (max_le_iff.mp hl).2 hU hv
  unfold alternatingCost
  rw [Nat.cast_mul,Nat.cast_add]
  exact (mul_le_mul (alternating_bound hH hε) (add_le_add hx hy) (by positivity)
    (by positivity)).trans_eq (by ring)

/-- Absorb either final response using a majorant of both its condition number
and the curvature penalty. -/
theorem response_majorant {a : Scale} {H U ε Z : ℝ} (ha : 0 < a.μ)
    (hr : (plan A a).Z ≤ Z) (hH : 1 ≤ H) (hl : responseLog A a ε ≤ H)
    (hU : ξ ≤ U) (hu : a.ratio ≤ 9*U) :
    (responseCost A a ε:ℝ) ≤ 96*Z*ξ^2*Real.sqrt U*H^2 := by
  have hZ := (plan_one A a).trans hr
  have hξ := A.one
  have hL := a.smooth
  have hk : condition a.L⁻¹ a.μ ξ ≤ 9*U := by
    unfold condition
    rw [(riemaconSCCondition_cap (inv_pos.mpr hL) hξ ha).2]
    apply max_le _ (by linarith only [hU])
    rwa [show riemaconSCCondition a.L⁻¹ a.μ = a.ratio by
      unfold riemaconSCCondition Scale.ratio; field_simp]
  have he : Real.sqrt (ξ*condition a.L⁻¹ a.μ ξ) ≤ 3*ξ*Real.sqrt U := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    have hp := mul_le_mul_of_nonneg_left hk (zero_le_one.trans hξ)
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hξ (show 1 ≤ 2 by norm_num))
      (show 0 ≤ U by linarith)
    nlinarith only [hp,hh]
  exact (response_bound ha hr hH hl).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 32*Z*ξ)) (sq_nonneg H)).trans_eq (by ring))

/-- The logs incurred by one level, apart from the calls at its centers. -/
def levelLog (B : Domain N D ξ) (a b : Scale) (L γ ε : ℝ) :=
  let t := accuracy a b L ε
  max (mirrorLog γ D t) (responseLog B b t)

/-- Logs depending on the middle target `σ`. -/
def primalLog (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (σ : ℝ) :=
  let a := shifted A F.a hγ
  let b := shifted B F.b hη
  let τ := request F.b a F.cross ξ η σ
  max (levelLog A F.b a F.cross η σ) (alternatingLog D (Real.sqrt (b.μ/a.μ)) (max a.G b.G) τ)

/-- The relative logarithms do not involve `ε`. -/
def fixedLog (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :=
  max 1 (max (blockLog A (shifted A F.a hγ)) (blockLog B (shifted B F.b hη)))

def totalLog (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (ε : ℝ) :=
  let σ := request F.a F.b F.cross ξ γ ε
  max 1 (max (levelLog B F.a F.b F.cross γ ε) (primalLog A B F hγ hη σ))

def innerWidth (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :=
  width ξ (shifted A F.a hγ) (shifted B F.b hη)

private theorem combine_primal {K U H Λ n p q Z : ℝ} (hξ : 1 ≤ ξ) (hZ : 1 ≤ Z) (hk : 1 ≤ K)
    (hu : 1 ≤ U) (hl : 1 ≤ Λ) (hH : 1 ≤ H) (hp : 0 ≤ p)
    (hn : n ≤ 4*Real.sqrt (ξ*K)*H) (hb : p ≤ 14400*Z*ξ^2*Real.sqrt U*Λ*H)
    (hc : q ≤ 96*Z*ξ^2*Real.sqrt U*H^2) :
    n*p+q ≤ 58000*Z*ξ^2*Real.sqrt (ξ*K*U)*Λ*H^2 := by
  have h := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hξ hk)
  have hx := mul_le_mul hn hb hp (by positivity)
  have hy := le_mul_of_one_le_right (by positivity : 0 ≤ 96*Z*ξ^2*Real.sqrt U*H^2)
    (one_le_mul_of_one_le_of_one_le h hl)
  rw [Real.sqrt_mul (by positivity : 0 ≤ ξ*K)]
  linarith only [hx,hc.trans hy,show 0 ≤ Z*ξ^2*Real.sqrt (ξ*K)*Real.sqrt U*Λ*H^2 by positivity]

/-- A product bound before choosing the shifts. It also applies when the
original first slice is weakly convex. -/
theorem primal_bound {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}
    {γ η σ H Z : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (ha : 0 < F.a.μ+γ⁻¹) (hb : 0 < F.b.μ)
    (hx : (plan A (shifted A F.a hγ)).Z ≤ Z) (hy : (plan B (shifted B F.b hη)).Z ≤ Z)
    (hH : 1 ≤ H) (hl : primalLog A B F hγ hη σ ≤ H) :
    (primalCost A B F hγ hη σ:ℝ) ≤ 58000*Z*ξ^2*
      Real.sqrt (ξ * condition η F.b.μ ξ * innerWidth A B F hγ hη)*fixedLog A B F hγ hη*H^2 := by
  let a := shifted A F.a hγ
  let b := shifted B F.b hη
  have h₁ : 0 < a.μ := ha
  have h₂ : 0 < b.μ := add_pos hb (inv_pos.mpr hη)
  obtain ⟨hU,hξ,hu,hv⟩ := width_spec A.one h₁ h₂
  obtain ⟨hh,hp⟩ := max_le_iff.mp hl
  obtain ⟨hr,hs⟩ := max_le_iff.mp hh
  have hk : 1 ≤ condition η F.b.μ ξ := by linarith only [condition_ge A.one hη hb,A.one]
  have hm := rounds_bound A.one hη hb hH hr
  have hn := response_majorant h₁ hx hH hs hξ (by linarith only [hU,hu])
  have ht := alternatingCost_bound h₁ h₂ hU hu hv hx hy (show 1 ≤ fixedLog A B F hγ hη from le_max_left ..)
    hH (le_max_right ..) hp
  unfold primalCost levelCost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  exact combine_primal A.one ((plan_one A a).trans hx) hk hU (le_max_left ..) hH (by positivity) hm ht hn

end Profile
end Lemmata.RiemannianMinMax.Ramma
