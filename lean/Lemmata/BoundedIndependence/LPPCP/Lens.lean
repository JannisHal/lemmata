module

public import Lemmata.BoundedIndependence.LPPCP.Square
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.Schwarz

/-! Complex noise, Part I: a lens parametrization and the scalar two-point bound.
The parametrization `z/(1+√(1-z²))` avoids branch identities for quotients of roots. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Complex Metric
open scoped ComplexConjugate
namespace LPPCP

def lens (z : ℂ) := z / (1 + Complex.sqrt (1-z^2))
@[simp] lemma lens_zero : lens 0 = 0 := by simp [lens]

lemma lens_denom (z : ℂ) : 1 ≤ ‖1 + Complex.sqrt (1-z^2)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, Complex.sqrt, Complex.cpow_inv_two_re]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

lemma lens_norm {z : ℂ} (hz : ‖z‖ < 1) : ‖lens z‖ < 1 := by
  rw [lens, norm_div]; exact (div_lt_one (by linarith [lens_denom z])).mpr (hz.trans_le (lens_denom z))

lemma lens_diff {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ lens z := by
  have h : 1 - z^2 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr; left
    have he := re_le_norm (z^2)
    rw [norm_pow] at he; rw [sub_re, one_re]; nlinarith [norm_nonneg z]
  have hn : 1 + Complex.sqrt (1-z^2) ≠ 0 := norm_pos_iff.mp (by linarith [lens_denom z])
  have hs : DifferentiableAt ℂ (fun w : ℂ => Complex.sqrt (1-w^2)) z :=
    DifferentiableAt.comp (g := Complex.sqrt) (f := fun w : ℂ => 1-w^2) z
      (Complex.differentiableAt_sqrt h) (by fun_prop)
  exact (show DifferentiableAt ℂ (fun w : ℂ => w) z by fun_prop).div (hs.const_add 1) hn

lemma lens_equation (z : ℂ) : 2 * lens z = z * (1 + lens z ^ 2) := by
  have hn : 1 + Complex.sqrt (1-z^2) ≠ 0 := norm_pos_iff.mp (by linarith [lens_denom z])
  have he : Complex.sqrt (1-z^2) ^ 2 = 1-z^2 := by
    rw [Complex.sqrt, ← cpow_mul_nat]; norm_num
  unfold lens; field_simp
  linear_combination -z * he

lemma lens_region {z : ℂ} (hz : ‖z‖ < 1) : 2 * |(lens z).im| ≤ 1 - normSq (lens z) := by
  let w := lens z
  have h := congrArg norm (lens_equation z)
  rw [norm_mul, norm_mul, norm_ofNat] at h
  have he : 2 * ‖w‖ ≤ ‖1+w^2‖ := h.trans_le (mul_le_of_le_one_left (norm_nonneg _) hz.le)
  have hid : ‖1+w^2‖^2 = (1 + normSq w)^2 - 4*w.im^2 := by
    rw [Complex.sq_norm]
    simp only [normSq_apply, pow_two, add_re, add_im, one_re, one_im, mul_re, mul_im]; ring
  have h₁ := pow_le_pow_left₀ (by positivity) he 2
  rw [hid, mul_pow, Complex.sq_norm] at h₁
  have h₂ : normSq w < 1 := by rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) (lens_norm hz) (by decide)
  change 2 * |w.im| ≤ 1 - normSq w
  nlinarith [sq_abs w.im]

def radius (r : ℝ) := 2*r / (1+r^2)

lemma radius_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radius r := by unfold radius; positivity
lemma radius_lt {r : ℝ} (hr : r < 1) : radius r < 1 := by
  apply (div_lt_one (by positivity : 0 < 1+r^2)).mpr; nlinarith
lemma radius_mem {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : (radius r : ℂ) ∈ ball (0:ℂ) 1 := by
  simpa [mem_ball, Real.norm_eq_abs, abs_of_nonneg (radius_nn hr)] using radius_lt hr'

lemma lens_radius {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : lens (radius r) = (r : ℂ) := by
  let w := lens (radius r)
  have he : 2*w = (2*r / (1+(r:ℂ)^2))*(1+w^2) := by
    have h := lens_equation (radius r : ℂ)
    change 2*w = (radius r : ℂ)*(1+w^2) at h
    rw [h]; unfold radius; push_cast; rfl
  have hn : 1+(r:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1+r^2:ℝ) ≠ 0)
  field_simp at he
  have hp : (w-r)*(1-r*w) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hp with h|h
  · exact sub_eq_zero.mp h
  · have hw : ‖w‖ < 1 := lens_norm (by simpa using radius_mem hr hr')
    have he' := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at he'
    nlinarith [norm_nonneg w]

lemma pair_fourth (a b : ℂ) :
    ‖a+b‖^4 + ‖a-b‖^4 = 2*(normSq a + normSq b)^2 + 8*(a*conj b).re^2 := by
  rw [show 4 = 2*2 by rfl, pow_mul, pow_mul ‖a-b‖, Complex.sq_norm, Complex.sq_norm, normSq_add, normSq_sub]; ring

/-- Rotation of the real part, with loss at most the imaginary part of the multiplier. -/
private lemma rotation (w z : ℂ) (hw : normSq w ≤ 1) :
    (z * conj w).re^2 ≤ z.re^2 + |w.im| * normSq z := by
  have he : |w.im*(z.im^2-z.re^2) + w.re*(2*z.re*z.im)| ≤ normSq z := by
    have hs : (w.im*(z.im^2-z.re^2) + w.re*(2*z.re*z.im))^2 +
        (w.re*(z.im^2-z.re^2) - w.im*(2*z.re*z.im))^2 = normSq w * (normSq z)^2 := by
      simp only [normSq_apply]; ring
    have hh := hs.trans_le (mul_le_of_le_one_left (sq_nonneg _) hw)
    exact le_of_sq_le_sq (by rw [sq_abs]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh)
      (normSq_nonneg _)
  have hb := (le_abs_self (w.im*(w.im*(z.im^2-z.re^2) + w.re*(2*z.re*z.im)))).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _) :
      |w.im*(w.im*(z.im^2-z.re^2) + w.re*(2*z.re*z.im))| ≤ |w.im| * normSq z)
  rw [mul_re, conj_re, conj_im]
  rw [normSq_apply] at hw
  nlinarith only [hb, mul_le_mul_of_nonneg_right hw (sq_nonneg z.re)]

lemma complex_two_point (w : ℂ) (hw : 2*|w.im| ≤ 1 - normSq w) (a b : ℂ) :
    ‖a+w*b‖^4 + ‖a-w*b‖^4 ≤ ‖a+b‖^4 + ‖a-b‖^4 := by
  have h : normSq w ≤ 1 := by linarith [abs_nonneg w.im]
  have he := rotation w (a * conj b) h
  rw [normSq_mul, normSq_conj] at he
  rw [pair_fourth, pair_fourth, normSq_mul, map_mul, mul_comm (conj w), ← mul_assoc]
  have h₁ : (normSq w)^2 ≤ 1 := pow_le_one₀ (normSq_nonneg _) h
  nlinarith only [he, mul_le_mul_of_nonneg_right hw (mul_nonneg (normSq_nonneg a) (normSq_nonneg b)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (normSq b))]
end LPPCP
