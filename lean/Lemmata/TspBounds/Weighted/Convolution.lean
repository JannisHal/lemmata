module

public import Lemmata.TspBounds.Weighted.Descriptions

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Average all three colours, with dependence between colours restricted
to the even parity check at a row. -/
noncomputable section
namespace TspWeighted
open Finset TspCount
open scoped BigOperators
variable {l n : ℕ}

section
local instance : Zero Bool := ⟨false⟩
local instance : Add Bool := ⟨(· ^^ ·)⟩
local instance : Neg Bool := ⟨id⟩
local instance : AddGroup Bool where
  add_assoc a b c := Bool.xor_assoc _ _ _
  zero_add a := Bool.false_xor a
  add_zero a := Bool.xor_false a
  neg_add_cancel a := Bool.xor_self a
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem convolution (l n : ℕ) :
    (∑ x : Word l n, ∑ y, amps x * (amps y * amps (plus x y))) ≤
      (2:ℝ)^(3*l*n) * (n+1:ℝ)^(9*l) := by
  have he : (Fintype.card (Word l n):ℝ) = 2^(6*l*n) := by
    simp only [Word,FixedHost.Rank.Cube,Fintype.card_fun,Fintype.card_bool,row_card]
    push_cast; rfl
  have hc := TspSwitch.three_colors (amps (l := l) (n := n)) amps_nn
  rw [he,amps_sq] at hc
  refine (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (amps_nn _) (mul_nonneg (amps_nn _) (amps_nn _))) (by positivity)
    (show (2:ℕ) ≠ 0 by decide)).mp ?_
  rw [mul_pow,← pow_mul,← pow_mul,show 3*l*n*2 = 6*l*n by ring,
    show 9*l*2 = 6*l*3 by ring,pow_mul (n+1:ℝ) (6*l)]
  exact hc
end

lemma three_factors (x y : Word l n) :
    (𝔼 w : Wiring l n, ∏ c, colorMass c (scatter (w c) (evenRow x y c))) ≤
      amps x * (amps y * amps (plus x y)) * factor l n ^ 3 := by
  rw [mean_prod (fun c σ => colorMass c (scatter σ (evenRow x y c)))]
  refine (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => color_nn _ _)
    (fun c _ => layer_bound (evenRow x y c) c)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,show Fintype.card Color = 3 from Fintype.card_fin _,
    Fin.prod_univ_three,mul_assoc (amps _)]
  rfl

def bound (l n : ℕ) := (n+1:ℝ)^(27*l) * 2^(3*n+3*l*n) * P^(3*l*n)

theorem expected_sum (l n : ℕ) :
    (𝔼 w : Wiring l n, ∑ t, Z w t) ≤ bound l n := by
  simp only [sum_Z,expect_sum_comm]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => three_factors x y).trans ?_
  simp only [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (convolution l n) (pow_nonneg factor_nn 3)).trans_eq ?_
  unfold factor bound
  ring

end TspWeighted
