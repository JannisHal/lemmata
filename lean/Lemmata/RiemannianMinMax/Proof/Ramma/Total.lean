module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Profile

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian

noncomputable section Total

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

private theorem ratio_transfer {η U : ℝ} (B : Domain N D ξ) {b : Scale} (hb : 0 < b.μ) (hη : 0 < η)
    (hu : (shifted B b hη).ratio ≤ U) : b.ratio ≤ 9 * (condition η b.μ ξ * U) := by
  have hξ := B.one
  have hL := b.smooth
  have hz := zeta_pos B.κ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) B.nonneg)
  have hk : 1 ≤ condition η b.μ ξ := by linarith only [condition_ge hξ hη hb,hξ]
  have hm : η⁻¹/b.μ ≤ condition η b.μ ξ := by
    unfold condition
    rw [(riemaconSCCondition_cap hη hξ hb).2]
    apply le_max_of_le_left
    unfold riemaconSCCondition
    exact le_of_eq (by field_simp)
  have h₀ : 0 < (shifted B b hη).ratio := Scale.ratio_pos (add_pos hb (inv_pos.mpr hη))
  calc
    b.ratio ≤ (1+η⁻¹/b.μ)*(shifted B b hη).ratio := by
      rw [show (1+η⁻¹/b.μ)*(shifted B b hη).ratio = (b.L + zeta B.κ (2*D)/η)/b.μ by
        unfold Scale.ratio; dsimp only [shifted]; field_simp]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb.le
    _ ≤ (9*condition η b.μ ξ)*U := mul_le_mul (by linarith only [hk,hm]) hu h₀.le (by positivity)
    _ = _ := mul_assoc ..

private theorem combine_total {ξ X Y U H Λ n p q Z : ℝ} (hξ : 1 ≤ ξ) (hZ : 1 ≤ Z) (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (hu : 1 ≤ U) (hl : 1 ≤ Λ) (hH : 1 ≤ H) (hp : 0 ≤ p)
    (hn : n ≤ 4*Real.sqrt (ξ*X)*H) (hb : p ≤ 58000*Z*ξ^2*Real.sqrt (ξ*Y*U)*Λ*H^2)
    (hc : q ≤ 96*Z*ξ^2*Real.sqrt (Y*U)*H^2) :
    n*p+q ≤ 240000*Z*ξ^3*Real.sqrt (X*Y*U)*Λ*H^3 := by
  have hz := mul_le_mul hn hb hp (by positivity)
  have he : Real.sqrt (ξ*X)*Real.sqrt (ξ*Y*U) = ξ*Real.sqrt (X*Y*U) := by
    rw [← Real.sqrt_mul (by positivity),show ξ*X*(ξ*Y*U)= ξ^2*(X*Y*U) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have hi := hz.trans_eq (show 4*Real.sqrt (ξ*X)*H*(58000*Z*ξ^2*Real.sqrt (ξ*Y*U)*Λ*H^2) =
      232000*Z*ξ^3*Real.sqrt (X*Y*U)*Λ*H^3 by linear_combination 232000 * Z * ξ^2 * Λ * H^3 * he)
  have hg : Real.sqrt (Y*U) ≤ Real.sqrt (X*Y*U) := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hx) (by positivity))
  have hj : q ≤ 96*Z*ξ^3*Real.sqrt (X*Y*U)*Λ*H^3 := by
    apply hc.trans
    rw [show 96*Z*ξ^3*Real.sqrt (X*Y*U)*Λ*H^3 = 96*Z*ξ^2*Real.sqrt (X*Y*U)*H^2*(ξ*Λ*H) by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (sq_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hξ hl) hH))
  linarith only [hi,hj,show 0 ≤ Z*ξ^3*Real.sqrt (X*Y*U)*Λ*H^3 by positivity]

/-- The factorized complexity bound with explicit logarithms and arbitrary
positive shifts. `fixedLog` contains no target accuracy. -/
theorem total_bound {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}
    {γ η Z : ℝ} (hγ : 0 < γ) (hη : 0 < η) (ε : ℝ)
    (ha : 0 < F.a.μ) (hb : 0 < F.b.μ)
    (hx : (plan A (shifted A F.a hγ)).Z ≤ Z) (hy : (plan B (shifted B F.b hη)).Z ≤ Z)
    (hz : (plan B F.b).Z ≤ Z) :
    (total A B F hγ hη ε:ℝ) ≤ 240000*Z*ξ^3*Real.sqrt (condition γ F.a.μ ξ *
      condition η F.b.μ ξ * innerWidth A B F hγ hη)*fixedLog A B F hγ hη*(totalLog A B F hγ hη ε)^3 := by
  let H := totalLog A B F hγ hη ε
  have hH : 1 ≤ H := le_max_left ..
  have hlog := max_le_iff.mp (show totalLog A B F hγ hη ε ≤ H from le_rfl)
  obtain ⟨hl,hr⟩ := max_le_iff.mp hlog.2
  obtain ⟨hm,hs⟩ := max_le_iff.mp hl
  have hξ := A.one
  have ha' : 0 < (shifted A F.a hγ).μ := add_pos ha (inv_pos.mpr hγ)
  have hb' : 0 < (shifted B F.b hη).μ := add_pos hb (inv_pos.mpr hη)
  obtain ⟨hU,hξU,_,hu⟩ := width_spec hξ ha' hb'
  have hX : 1 ≤ condition γ F.a.μ ξ := by linarith only [condition_ge hξ hγ ha,hξ]
  have hY : 1 ≤ condition η F.b.μ ξ := by linarith only [condition_ge hξ hη hb,hξ]
  have hp := primal_bound hγ hη ha' hb hx hy hH hr
  have hq := response_majorant hb hz hH hs (hξU.trans (le_mul_of_one_le_left
    (zero_le_one.trans hU) hY)) (ratio_transfer B hb hη hu)
  have hn := rounds_bound hξ hγ ha hH hm
  unfold total levelCost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  exact combine_total hξ ((plan_one B F.b).trans hz) hX hY hU (le_max_left ..) hH (by positivity) hn hp hq

end Total
end Lemmata.RiemannianMinMax.Ramma
