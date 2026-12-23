module
public import Lemmata.LogarithmicLinearOracleComplexity.Feasible
public import Lemmata.LogarithmicLinearOracleComplexity.Extension

/-! Explicit constants for the big-O estimates. The constants in the
feasible method depend only on the depth β. -/
@[expose] public section
noncomputable section
open Real
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {D G ε : ℝ}

theorem extensionRate {d : ℕ} (hd : 0 < d) (he : 0 < ε) (hlt : ε < D*G) :
    (budget d D G ε : ℝ) ≤ (108 + 1/log 2) * d^2 * log (2*D*G/ε) := by
  let L := log (2*D*G/ε)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hL : log 2 ≤ L := log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hl := h₂.trans_le hL
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 2*D*G/ε := div_pos (by linarith) he
  have hlog : log (512*D*G/ε) ≤ 9 * L := by
    rw [show 512*D*G/ε = 2^8*(2*D*G/ε) by ring, log_mul (by norm_num) hp.ne', log_pow]
    push_cast
    unfold L at *
    linarith
  have hc : 4*(d:ℝ)*(2*d+1) ≤ 12*(d:ℝ)^2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4*(d:ℝ)*(2*d+1))
  have h₃ : 1 ≤ (1/log 2) * d^2 * L := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h₂]
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (d:ℝ)^2 by nlinarith) hl.le]
  have hpos : 0 ≤ log (512*D*G/ε) := log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  have hc' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*(d:ℝ)*(2*d+1)*log (512*D*G/ε))
  unfold budget
  change _ ≤ (108+1/log 2)*(d:ℝ)^2*L
  linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 9*L)]

namespace Parameters
variable (p : Parameters)
def factor := 4 + log (1/p.β) / log 2
def foConst := (p.factor + 3)/p.c + 5/log 2
def lmoConst := p.foConst * (2/log 2 + 2*p.factor/p.b)

theorem depthFactors :
    3 ≤ p.factor ∧
    log (p.divisor/p.α) ≤ p.factor * log (2*p.d) ∧
    log p.k ≤ p.factor * log (2*p.d) ∧
    log (4*√p.d) ≤ 2*log (2*p.d) := by
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast p.dim
  have hβ := p.depth
  have hsmall := p.half
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hb : 0 ≤ log (1/p.β) := log_nonneg ((le_div_iff₀ hβ).mpr (by linarith))
  have hL : log 2 ≤ log (2*p.d) := log_le_log (by norm_num) (by linarith)
  have hfac : 3 ≤ p.factor := by unfold factor; linarith [div_nonneg hb h₂.le]
  have ha : log (p.divisor/p.α) ≤ p.factor * log (2*p.d) := by
    refine le_trans (log_le_log (div_pos p.divisorPos p.constants.1)
      (div_le_div_of_nonneg_right p.divisorBounds.2 p.constants.1.le)) ?_
    have eq : 8/p.α = 2^4*(p.d:ℝ)^2*(1/p.β) := by unfold α; field_simp; ring
    rw [eq, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    have aux := mul_le_mul_of_nonneg_left hL (div_nonneg hb h₂.le)
    rw [div_mul_cancel₀ _ h₂.ne'] at aux
    unfold factor
    rw [log_mul (by norm_num) (by positivity)] at aux ⊢
    push_cast
    linarith [log_nonneg hd]
  refine ⟨hfac,ha,le_trans (log_le_log p.constants.2.2.2.2 ?_) ha,?_⟩
  · refine le_trans (b := 4/p.α) ?_ (div_le_div_of_nonneg_right p.divisorBounds.1 p.constants.1.le)
    unfold k α
    field_simp
    nlinarith
  · rw [log_mul (by norm_num) (by positivity), log_sqrt (by positivity),
      log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    linarith [log_nonneg hd]

set_option maxHeartbeats 800000 in
theorem feasibleRate (hD : 0 < D) (hG : 0 < G) (he : 0 < ε) (hlt : ε < D*G) :
    max 1 (p.foLimit D (ε/(4*G)) + 1) ≤ p.foConst*p.d*log (2*p.d*D*G/ε) ∧
    max 0 (p.linearLimit D (ε/(4*G)) + 1) ≤
      p.lmoConst*p.d^2*log (2*p.d)*log (2*p.d*D*G/ε) := by
  let B := log (2*p.d)
  let S := log (2*p.d*D*G/ε)
  let r := ε/(4*G)
  let J := p.cutLimit D r
  let H := halves D r
  let F := 1+J+H
  let A := p.factor
  have hr : 0 < r := by unfold r; positivity
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast p.dim
  obtain ⟨ha,ha',hb,hc,_⟩ := p.constants
  obtain ⟨hA,hα,hk,hroot⟩ := p.depthFactors
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hB : log 2 ≤ B := log_le_log (by norm_num) (by linarith)
  have hBp := h₂.trans_le hB
  have hS : S = B + log (D*G/ε) := by
    unfold S B
    rw [show 2*p.d*D*G/ε = 2*p.d*(D*G/ε) by ring, log_mul (by positivity) (by positivity)]
  have hL := log_nonneg ((le_div_iff₀ he).mpr (by linarith) : 1 ≤ D*G/ε)
  have hBS : B ≤ S := by linarith
  have hSp := hBp.trans_le hBS
  have hDS : S ≤ p.d*S := le_mul_of_one_le_left hSp.le hd
  have hDB : B ≤ p.d*B := le_mul_of_one_le_left hBp.le hd
  have hlog : log (4*D*√p.d/(p.α*r)) = log (4/p.α) + log (4*√p.d) + log (D*G/ε) := by
    rw [show 4*D*√p.d/(p.α*r) = (4/p.α)*(4*√p.d)*(D*G/ε) by unfold r; field_simp,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  have hJ : J ≤ (A+3)/p.c * p.d * S := by
    unfold J cutLimit
    rw [hlog, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    rw [mul_comm (A+3), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hα₀ : log (4/p.α) ≤ A * B :=
      (log_le_log (by positivity) (div_le_div_of_nonneg_right p.divisorBounds.1 ha.le)).trans hα
    change log (4*√p.d) ≤ 2*B at hroot
    have hA' : 3 ≤ A := hA
    nlinarith
  have hHlog : log (D/r) = 2*log 2 + log (D*G/ε) := by
    rw [show D/r = 2^2*(D*G/ε) by unfold r; field_simp; ring,
      log_mul (by positivity) (by positivity), log_pow]
    norm_num
  have hH : H+2 ≤ 5/log 2 * p.d * S := by
    unfold H halves
    rw [hHlog, div_mul_eq_mul_div, div_mul_eq_mul_div, div_add', div_le_div_iff_of_pos_right h₂]
    linarith
    exact h₂.ne'
  have hF : F+1 ≤ p.foConst*p.d*S := by
    unfold F foConst
    unfold A at hJ
    linarith
  have hH' : 0 ≤ H := div_nonneg (by rw [hHlog]; linarith) h₂.le
  have hJ' : 0 ≤ J := by
    unfold J cutLimit
    rw [hlog]
    have h₁ := log_nonneg ((le_div_iff₀ ha).mpr (by linarith) : 1 ≤ 4/p.α)
    have h₃ := log_nonneg (show 1 ≤ 4*√p.d by linarith [one_le_sqrt.mpr hd])
    positivity
  have hF' : 1 ≤ F := by unfold F; linarith
  refine ⟨max_le (by linarith) hF, ?_⟩
  have hAB : 2*B ≤ A*B := mul_le_mul_of_nonneg_right (by exact le_trans (by norm_num) hA) hBp.le
  have hAB' : log 2 ≤ A*B := by linarith
  have hcost : p.lmoLimit J H + 1 ≤ F*(2+p.d/p.b*(2*A*B)) := by
    have h₁ : F*(p.d/p.b*log (p.divisor/p.α)) ≤ F*(p.d/p.b*(A*B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα (by positivity)) (by linarith)
    have h₂' : log (4*√p.d) + J*log p.k + H*log 2 ≤ F*(A*B) := by
      unfold F
      change log (4*√p.d) ≤ 2*B at hroot
      change log p.k ≤ A*B at hk
      linarith [mul_le_mul_of_nonneg_left hk hJ', mul_le_mul_of_nonneg_left hAB' hH']
    have h₃ := mul_le_mul_of_nonneg_left h₂' (by positivity : 0 ≤ (p.d:ℝ)/p.b)
    change F*(1+p.d/p.b*log (p.divisor/p.α)) + p.d/p.b*(_ + _ + _) + 1 ≤ _
    linarith
  have hcoef : 2+p.d/p.b*(2*A*B) ≤ (2/log 2 + 2*A/p.b)*p.d*B := by
    have hl : 2 ≤ 2/log 2*p.d*B := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h₂]
      linarith
    linear_combination hl
  have hAp : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hcoef' : 0 ≤ (2/log 2 + 2*A/p.b)*p.d*B := by positivity
  have hfinal := mul_le_mul (show F ≤ p.foConst*p.d*S by linarith)
    hcoef (by positivity) (by linarith)
  have eq : p.lmoConst*p.d^2*B*S = p.foConst*p.d*S*((2/log 2 + 2*A/p.b)*p.d*B) := by
    unfold lmoConst A
    ring
  change max 0 (p.lmoLimit J H + 1) ≤ p.lmoConst*p.d^2*B*S
  rw [eq]
  exact max_le (mul_nonneg (by linarith) hcoef') (hcost.trans hfinal)
end Parameters
end Lemmata.LogarithmicLinearOracleComplexity
