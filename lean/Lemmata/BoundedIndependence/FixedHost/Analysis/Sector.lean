module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Lens
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank

/-!
The power map (1−w)^(2/3) takes the closed disk into the sector
of angle ±π/3. A fractional linear map sends that sector into the
fourth-norm lens. The combined map factors at zero, including at the
unit circle. This attains a power 3/2 in the small-shift estimate.
-/
def sector (w : ℂ) := (1-w) ^ (((2/3:ℝ):ℂ))
def diskMap (w : ℂ) := (1-sector w) / (1+sector w)
def diskScale (w : ℂ) := (2-w) / ((1+sector w+sector w^2) * (1+sector w))
def gain (s : ℝ) := ((1-s)/(1+s)) ^ (3/2:ℝ)

lemma sector_cube (w : ℂ) : sector w ^ 3 = (1-w)^2 := by
  rw [sector,← Complex.cpow_mul_nat]
  norm_num

lemma sector_bound {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖sector w‖ ≤ 2*(sector w).re := by
  have hh : 0 ≤ (1-w).re := by
    rw [Complex.sub_re,Complex.one_re]; linarith [Complex.re_le_norm w]
  by_cases hz : 1-w = 0
  · rw [sector,hz,Complex.zero_cpow (by norm_num)]
    simp
  have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hh
  have ht : |(Complex.log (1-w) * (((2/3:ℝ):ℂ))).im| ≤ Real.pi / 3 := by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
      Complex.log_im,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
    linarith
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) ht
  rw [Real.cos_pi_div_three,Real.cos_abs] at hc
  rw [sector,Complex.cpow_def_of_ne_zero hz,Complex.norm_exp,Complex.exp_re]
  linarith [mul_le_mul_of_nonneg_left hc
    (Real.exp_pos (Complex.log (1-w) * (((2/3:ℝ):ℂ))).re).le]

lemma sector_real {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (sector w).re := by
  linarith [sector_bound hw,norm_nonneg (sector w)]

lemma sector_imag {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (sector w).im^2 ≤ 3*(sector w).re^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (sector_bound hw) 2
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  linarith

lemma sector_nz {w : ℂ} (hw : ‖w‖ ≤ 1) : 1 + sector w ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
  linarith [sector_real hw]

lemma denom_nz {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1+sector w+sector w^2) * (1+sector w) ≠ 0 := by
  refine mul_ne_zero ?_ (sector_nz hw)
  intro h
  rw [sq] at h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re,Complex.mul_re,
    Complex.add_im,Complex.one_im,Complex.zero_im,Complex.mul_im] at hi hr
  have hm : (sector w).im * (1+2*(sector w).re) = 0 := by linarith
  have him := (mul_eq_zero.mp hm).resolve_right (by linarith [sector_real hw])
  rw [him] at hr
  nlinarith [sector_real hw]

lemma disk_factor {w : ℂ} (hw : ‖w‖ ≤ 1) : diskMap w = w * diskScale w := by
  rw [diskMap,diskScale,← mul_div_assoc,div_eq_div_iff (sector_nz hw) (denom_nz hw)]
  linear_combination -(1+sector w) * sector_cube w

lemma disk_lens {w : ℂ} (hw : ‖w‖ ≤ 1) : Lens (diskMap w) := by
  let z := sector w
  have hn : 0 < Complex.normSq (1+z) := Complex.normSq_pos.mpr (sector_nz hw)
  have he : Complex.normSq (1+z) - Complex.normSq (1-z) = 4*z.re := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.sub_re,
      Complex.add_im,Complex.one_im,Complex.sub_im]
    ring
  have hi : ((1-z)/(1+z)).im = -2*z.im / Complex.normSq (1+z) := by
    rw [Complex.div_im,← sub_div]
    simp only [Complex.sub_re,Complex.one_re,Complex.add_re,Complex.sub_im,
      Complex.one_im,Complex.add_im]
    ring
  change Lens ((1-z)/(1+z))
  rw [Lens,Complex.sq_norm,Complex.normSq_div,hi]
  have hr : 0 ≤ z.re := sector_real hw
  have hl : z.im^2 ≤ 3*z.re^2 := sector_imag hw
  constructor
  · rw [div_le_iff₀ hn]
    linarith
  · rw [← div_self hn.ne',← sub_div,he,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

lemma gain_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) : 0 < gain s :=
  Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

lemma gain_lt {s : ℝ} (hs : 0 < s) (hs' : s < 1) : gain s < 1 := by
  apply Real.rpow_lt_one (div_nonneg (by linarith) (by linarith)) _ (by norm_num)
  rw [div_lt_iff₀ (by linarith : 0 < 1+s)]
  linarith

lemma disk_real {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    diskMap ((1-gain s:ℝ) : ℂ) = s := by
  have ht : 0 < (1-s)/(1+s) := div_pos (by linarith) (by linarith)
  have he : sector ((1-gain s:ℝ) : ℂ) = ((1-s)/(1+s) : ℝ) := by
    rw [sector,Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel,
      ← Complex.ofReal_cpow (gain_pos hs hs').le,gain,← Real.rpow_mul ht.le]
    norm_num
  have hh : (1 - (1-s)/(1+s)) / (1 + (1-s)/(1+s)) = s := by
    have hu : 0 < 1+(1-s)/(1+s) := by linarith
    rw [div_eq_iff hu.ne']
    field_simp
    ring
  rw [diskMap,he,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_add,
    ← Complex.ofReal_div,hh]

lemma diskScale_diff {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableAt ℂ diskScale w := by
  have hh : 1-w ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm w]
  have hs : DifferentiableAt ℂ sector w :=
    ((differentiableAt_const (1:ℂ)).sub differentiableAt_fun_id).cpow_const hh
  have hp := (differentiableAt_const (1:ℂ)).add hs
  exact ((differentiableAt_const (2:ℂ)).sub differentiableAt_fun_id).div
    ((hp.add (hs.pow 2)).mul hp) (denom_nz hw.le)

lemma diskScale_cont {w : ℂ} (hw : ‖w‖ ≤ 1) : ContinuousAt diskScale w := by
  have hh : 0 ≤ (1-w).re := by
    rw [Complex.sub_re,Complex.one_re]; linarith [Complex.re_le_norm w]
  have hs : ContinuousAt sector w :=
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hh)
      (by norm_num : 0 < (((2/3:ℝ):ℂ)).re)).comp
      (continuousAt_const.sub (continuousAt_id' w))
  have hp := (continuousAt_const (y := (1:ℂ))).add hs
  exact ((continuousAt_const (y := (2:ℂ))).sub (continuousAt_id' w)).div
    ((hp.add (hs.pow 2)).mul hp) (denom_nz hw)

end FixedHost.Rank
