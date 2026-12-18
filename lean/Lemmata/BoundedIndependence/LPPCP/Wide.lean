module

public import Lemmata.BoundedIndependence.LPPCP.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The wider fourth-moment lens. The exact two-point quadratic form admits
half-angle π/3, rather than π/4. The gain from the conformal map will absorb
the logarithmic losses of the elementary matroid construction. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Complex Metric
open scoped ComplexConjugate
namespace LPPCP.Wide

private lemma rotation (w z : ℂ) (hw : normSq w < 1)
    (hy : 4*w.im^2 ≤ 3*(1-normSq w)^2) :
    2*(z * conj w).re^2 ≤ 2*z.re^2 + (1-normSq w)*normSq z := by
  let d := 1 - normSq w
  have hd : 0 < d := sub_pos.mpr hw
  have ht : 2*(d*w.re^2 + (d+2)*w.im^2) ≤ d*(d+2) := by
    have he : w.re^2 + w.im^2 = 1-d := by simp [d,normSq_apply,pow_two]
    change 4*w.im^2 ≤ 3*d^2 at hy
    linarith only [hy,congrArg (d * ·) he]
  have he := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (d+2)*z.re^2 + d*z.im^2 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < d*(d+2) by positivity)
  change d*(d+2)*(2*(z * conj w).re^2) ≤ d*(d+2)*(2*z.re^2+d*normSq z)
  rw [Complex.mul_re,conj_re,conj_im,normSq_apply]
  linarith only [he,sq_nonneg (d*w.re*z.im - (d+2)*w.im*z.re)]

lemma two_point (w : ℂ) (hw : normSq w < 1) (hy : 4*w.im^2 ≤ 3*(1-normSq w)^2) (a b : ℂ) :
    ‖a+w*b‖^4 + ‖a-w*b‖^4 ≤ ‖a+b‖^4 + ‖a-b‖^4 := by
  have he := rotation w (a * conj b) hw hy
  rw [normSq_mul,normSq_conj] at he
  rw [pair_fourth,pair_fourth,normSq_mul,map_mul,mul_comm (conj w),← mul_assoc]
  have h₁ : (normSq w)^2 ≤ 1 := pow_le_one₀ (normSq_nonneg _) hw.le
  linarith only [he,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (normSq b))]

def cayley (z : ℂ) := (1+z)/(1-z)
def sector (z : ℂ) := cayley z ^ ((↑(2/3:ℝ)):ℂ)
def disk (z : ℂ) := (sector z - 1)/(sector z + 1)

variable {z : ℂ}

lemma pole (hz : ‖z‖ < 1) : 1-z ≠ 0 := sub_ne_zero.mpr fun h => by simp [← h] at hz

lemma positive (hz : ‖z‖ < 1) : 0 < (cayley z).re := by
  have hn := normSq_pos.mpr (pole hz)
  have hs : normSq z < 1 := by rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  rw [cayley,div_re,← add_div]
  apply div_pos _ hn
  simp only [add_re,sub_re,add_im,sub_im,one_re,one_im]
  rw [normSq_apply] at hs; linarith

lemma angle (hz : ‖z‖ < 1) : 0 < (sector z).re ∧ (sector z).im^2 ≤ 3*(sector z).re^2 := by
  have hc := positive hz
  have hn : cayley z ≠ 0 := by intro h; rw [h,zero_re] at hc; exact lt_irrefl _ hc
  have hb : |(Complex.log (cayley z) * (↑(2/3:ℝ):ℂ)).im| ≤ Real.pi/3 := by
    rw [mul_im,ofReal_im,ofReal_re,mul_zero,zero_add,log_im,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2/3)]
    linarith only [abs_arg_le_pi_div_two_iff.mpr hc.le]
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hb
  rw [Real.cos_pi_div_three,Real.cos_abs] at hh
  have he : ‖sector z‖ ≤ 2*(sector z).re := by
    rw [sector,cpow_def_of_ne_zero hn,norm_exp,Complex.exp_re]
    linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (Complex.log (cayley z) * (↑(2/3:ℝ):ℂ)).re).le]
  have hp : 0 < ‖sector z‖ := by rw [sector,norm_cpow_real]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _
  have h := pow_le_pow_left₀ hp.le he 2
  rw [Complex.sq_norm,normSq_apply] at h
  exact ⟨by linarith only [hp,he],by linarith only [h]⟩

lemma denom (hz : ‖z‖ < 1) : sector z + 1 ≠ 0 := by
  intro he; have hr := congrArg Complex.re he
  rw [add_re,one_re,zero_re] at hr; linarith [(angle hz).1]

lemma region (hz : ‖z‖ < 1) :
    normSq (disk z) < 1 ∧ 4*(disk z).im^2 ≤ 3*(1-normSq (disk z))^2 := by
  obtain ⟨ha,hb⟩ := angle hz
  have hd := normSq_pos.mpr (denom hz)
  have h₁ : 1-normSq (disk z) = 4*(sector z).re / normSq (sector z+1) := by
    rw [disk,normSq_div,one_sub_div hd.ne']
    congr 1; simp only [normSq_apply,sub_re,add_re,one_re,sub_im,add_im,one_im]; ring
  have h₂ : (disk z).im = 2*(sector z).im / normSq (sector z+1) := by
    rw [disk,div_im,← sub_div]; congr 1; simp; ring
  constructor
  · exact sub_pos.mp (h₁.symm ▸ (by positivity : 0 < 4*(sector z).re / normSq (sector z+1)))
  · rw [h₂,h₁,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity); linarith only [hb]

lemma disk_zero : disk 0 = 0 := by simp [disk,sector,cayley]

lemma disk_diff (hz : ‖z‖ < 1) : DifferentiableAt ℂ disk z := by
  have hi : DifferentiableAt ℂ (fun w : ℂ => w) z := by fun_prop
  have hc : DifferentiableAt ℂ cayley z := (hi.const_add 1).div (hi.const_sub 1) (pole hz)
  have ht : DifferentiableAt ℂ sector z := hc.cpow_const (mem_slitPlane_iff.mpr (.inl (positive hz)))
  exact (ht.sub_const _).div (ht.add_const _) (denom hz)

lemma contract {m : ℕ} (f : Cube m → ℝ) (hz : ‖z‖ < 1) :
    ‖cnoise f (disk z)‖^4 ≤ ∑ x, f x ^ 4 := by
  rw [fourth_norm]; simp_rw [cnoise_apply]
  exact partial_contract_of _ (two_point _ (region hz).1 (region hz).2) f _

end LPPCP.Wide
