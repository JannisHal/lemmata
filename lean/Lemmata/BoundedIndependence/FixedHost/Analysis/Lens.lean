module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Tactic.LinearCombination
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank

open Finset Metric
open scoped InnerProductSpace

/-- The closed complex fourth-norm contraction region. -/
def Lens (z : ℂ) : Prop :=
  ‖z‖^2 ≤ 1 ∧ 4 * z.im^2 ≤ 3*(1-‖z‖^2)^2

lemma lens_quadratic {h k d : ℝ} (hd : 0 ≤ d) (he : d = 1 - (h^2+k^2))
    (hk : 4*k^2 ≤ 3*d^2) (x y : ℝ) :
    2*(h*x-k*y)^2 ≤ d*(x^2+y^2)+2*x^2 := by
  by_cases hz : d = 0
  · have hb : k = 0 := by nlinarith
    rw [hb,hz]
    have h1 : h^2 = 1 := by nlinarith
    simp only [zero_mul,sub_zero,zero_add,mul_pow,h1,one_mul]
    exact le_rfl
  have hp : 0 < 3*d+2*k^2 := by nlinarith [hd.lt_of_ne (Ne.symm hz)]
  have hl : 0 ≤ 3*d^2-4*k^2 := by nlinarith
  have ha : 0 ≤ (3*d+2*k^2) * (d*(x^2+y^2)+2*x^2-2*(h*x-k*y)^2) := by
    have hh := add_nonneg (sq_nonneg ((3*d+2*k^2)*x + (2*h*k)*y))
      (mul_nonneg hl (sq_nonneg y))
    rw [he] at hh ⊢
    linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ha hp)

lemma lens_real {h k A B x y : ℝ} (hz : h^2+k^2 ≤ 1) (hk : 4*k^2 ≤ 3*(1-(h^2+k^2))^2)
    (hxy : x^2+y^2 ≤ A*B) :
    (A+2*(h*x-k*y)+(h^2+k^2)*B)^2 + (A-2*(h*x-k*y)+(h^2+k^2)*B)^2 ≤
    (A+2*x+B)^2 + (A-2*x+B)^2 := by
  have hd := sub_nonneg.mpr hz
  have h1 := lens_quadratic hd rfl hk x y
  have h2 := mul_le_mul_of_nonneg_left hxy hd
  have h3 := mul_nonneg (mul_nonneg hd (show 0 ≤ 1+(h^2+k^2) by positivity)) (sq_nonneg B)
  linarith only [h1,h2,h3]

lemma lens_contract {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z : ℂ} (hz : Lens z) (v w : E) :
    ‖v + z • w‖^4 + ‖v - z • w‖^4 ≤ ‖v+w‖^4 + ‖v-w‖^4 := by
  have h (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hq := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) v w) 2
  rw [h,mul_pow] at hq
  rw [Lens,h] at hz
  have e4 (v : E) : ‖v‖^4 = (‖v‖^2)^2 := by ring
  simp only [e4,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex,
    inner_smul_right,norm_smul,mul_pow,Complex.mul_re,h]
  exact lens_real hz.1 hz.2 hq

end FixedHost.Rank
