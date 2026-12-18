module

public import Lemmata.BoundedIndependence.LPPCP.Wide
public import Lemmata.BoundedIndependence.LPPCP.Theorem

/-! Using the wider lens gives a sixth-power budget (deliberately rounding
11/2 up to 6) in place of the earlier seventh-power budget. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Real Metric
namespace LPPCP.Wide
variable {r θ η b : ℝ} {D l m t : ℕ}

def param (r : ℝ) := ((1+r)/(1-r))^(3/2:ℝ)
def pre (r : ℝ) := (param r-1)/(param r+1)

lemma param_ge (hr : 0 ≤ r) (hr' : r < 1) : 1 ≤ param r := by
  apply one_le_rpow _ (by norm_num); exact (one_le_div (by linarith)).mpr (by linarith)

lemma pre_nn (hr : 0 ≤ r) (hr' : r < 1) : 0 ≤ pre r := by
  have := param_ge hr hr'; exact div_nonneg (by linarith) (by linarith)

lemma pre_lt (hr : 0 ≤ r) (hr' : r < 1) : pre r < 1 := by
  have := param_ge hr hr'; exact (div_lt_one (by linarith : 0 < param r+1)).mpr (by linarith)

lemma pre_disk (hr : 0 ≤ r) (hr' : r < 1) : disk (pre r) = (r : ℂ) := by
  have hp := param_ge hr hr'
  have he : cayley (pre r) = (param r:ℂ) := by
    have ht : (1+pre r)/(1-pre r) = param r := by
      have hd : 0 < 1-pre r := sub_pos.mpr (pre_lt hr hr')
      rw [div_eq_iff hd.ne']; unfold pre
      have : 0 < param r+1 := by linarith
      field_simp; ring
    unfold cayley; exact_mod_cast ht
  have hs : sector (pre r) = (↑((1+r)/(1-r):ℝ) : ℂ) := by
    have hn : 0 < 1-r := sub_pos.mpr hr'
    rw [sector,he,← Complex.ofReal_cpow (by linarith : 0 ≤ param r)]
    unfold param; rw [← Real.rpow_mul (by positivity)]; norm_num
  have ha : 0 < 1-r := sub_pos.mpr hr'
  have hb : ((1+r)/(1-r)-1)/((1+r)/(1-r)+1) = r := by field_simp; ring
  rw [disk,hs]; exact_mod_cast hb

lemma pre_gap (hr : 0 ≤ r) (hr' : r < 1) : (1-r)^3 ≤ 8*(1-pre r)^2 := by
  have hp := param_ge hr hr'
  have hn := sub_pos.mpr hr'
  have hq : param r ^ 2 * (1-r)^3 = (1+r)^3 := by
    unfold param; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
    field_simp
  have ha : 1-pre r = 2/(param r+1) := by unfold pre; rw [one_sub_div (by linarith)]; ring
  have hb : (param r+1)^2 ≤ 4*param r^2 := by nlinarith
  rw [ha,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg hn.le 3),hq,
    pow_le_pow_left₀ (by positivity : 0 ≤ 1+r) (show 1+r ≤ 2 by linarith) 3]

lemma decay (hr : 0 ≤ r) (hr' : r < 1) (hD : 128*(l:ℝ)^2 ≤ (D:ℝ)^2*(1-r)^3) :
    pre r ^ (D+1) ≤ (1/16:ℝ)^l := by
  have hp := pre_lt hr hr'
  have hl : 4*(l:ℝ) ≤ D*(1-pre r) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (sub_nonneg.mpr hp.le))
    linarith only [hD,mul_le_mul_of_nonneg_left (pre_gap hr hr') (sq_nonneg (D:ℝ))]
  have he : exp (-4) ≤ 1/16 := by
    rw [exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) 4
    rw [← exp_nat_mul] at ht; norm_num at ht; exact ht
  calc
    _ ≤ exp (pre r-1) ^ (D+1) := pow_le_pow_left₀ (pre_nn hr hr') (by linarith [add_one_le_exp (pre r-1)]) _
    _ ≤ exp (-4)^l := by rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]; push_cast; linarith
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he _

lemma noise (m D : ℕ) (hr : 0 ≤ r) (hr' : r < 1) : NoiseApprox m D r (pre r ^ (D+1)) := by
  apply noise_approx_map m D disk_zero disk_diff (fun f _ hz => contract f hz)
    (pre_nn hr hr') _ (pre_disk hr hr')
  simpa [mem_ball,Real.norm_eq_abs,abs_of_nonneg (pre_nn hr hr')] using pre_lt hr hr'

theorem square (m : ℕ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hl : 1 ≤ l)
    (hD : 2^32 * (l:ℝ)^6 ≤ D*(1-θ)^3) : SquareApprox m D θ (10*(1/4:ℝ)^l) := by
  let τ := (1-θ)^2 / (2^19*(l:ℝ)^3)
  let r := 1-τ
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have ht := sub_pos.mpr hθ'
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ 1 := by
    unfold τ; rw [div_le_one (by positivity)]
    nlinarith [one_le_pow₀ (n := 3) hl',sq_nonneg θ]
  have hr : 0 ≤ r := sub_nonneg.mpr hτ'
  have hr' : r < 1 := by unfold r; linarith
  have hC : 1 ≤ 2*blockScale (2*l) θ := by
    unfold blockScale; push_cast; rw [← mul_div_assoc,le_div_iff₀ ht]; linarith
  have hs : (1-r)*(2*(↑(2*l):ℝ))*(2*blockScale (2*l) θ)^2 ≤ 1/32 := by
    apply le_of_eq; unfold r τ blockScale; push_cast
    rw [sub_sub_cancel]; field_simp; ring
  have hd : 128*(l:ℝ)^2 ≤ (D:ℝ)^2*(1-r)^3 := by
    unfold r τ; rw [sub_sub_cancel,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) hD 2,
      pow_le_pow_right₀ hl' (by decide : 11 ≤ 12)]
  exact square_of_estimates hθ hθ'.le hr hr'.le hC hs
    (mixed_bound m (by omega : 0 < 2*l) hθ hθ') (noise m D hr hr')
    (pow_nonneg (pre_nn hr hr') _) (decay hr hr' hd) le_rfl

lemma shifted (m : ℕ) (hη : 0 < η) (hη' : η ≤ 1) (hl : 4 ≤ l)
    (hD : 2^35*(l:ℝ)^6 ≤ D*η^3) :
    SquareApprox m D (√(1-η)) (exp (-(2*((l:ℝ)/4)))) := by
  have hθ : √(1-η) < 1 := by nlinarith [sq_sqrt (sub_nonneg.mpr hη')]
  have ht : η ≤ 2*(1-√(1-η)) := by
    nlinarith [sq_sqrt (sub_nonneg.mpr hη'),sq_nonneg (1-√(1-η))]
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le ht 3) (by positivity : (0:ℝ) ≤ D)
  rw [mul_pow] at hd
  have h := square (l := l) (D := D) m (sqrt_nonneg _) hθ (by omega) (by linarith only [hd,hD])
  exact h.mono (by positivity) (dyadic_error hl)

/-- Improved finite support estimate, independent of the matroid application. -/
theorem separated_six {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X} {ν : Law Y}
    {u : X → Cube m} {v : Y → Cube m} (hu : UniformTo μ u t) (hv : UniformTo ν v t)
    (hm : 0 < m) (hη : 0 < η) (hη' : η ≤ 1) (hb : 512 ≤ b) (h : b^6 ≤ t * η^9) :
    RankLB (slack u v η) (η/8 * exp (b/4096)) := by
  have ht : 4 ≤ t := by
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 512) hb 6
    have hh := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) t) (pow_le_one₀ hη.le hη' (n := 9))
    have he : (4:ℝ) ≤ t := by linarith only [hl,h,hh]
    exact_mod_cast he
  let D := t/4
  let l := ⌊b/(128*η)⌋₊
  have hD : 1 ≤ D := by unfold D; omega
  have hD' : 4*D ≤ t := by unfold D; omega
  have hD'' : (t:ℝ) ≤ 8*D := by exact_mod_cast (show t ≤ 8*D by unfold D; omega)
  have hl : 4 ≤ l := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith))
  have hl' : (l:ℝ)*(128*η) ≤ b := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (div_nonneg (by linarith) (by positivity)))
  have he : 2^35*(l:ℝ)^6 ≤ D*η^3 := by
    have h₁ := (pow_le_pow_left₀ (by positivity) hl' 6).trans h
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hD'' (by positivity))
    apply le_of_mul_le_mul_right _ (pow_pos hη 6)
    linarith only [h₂,show (0:ℝ) ≤ D*η^9 by positivity]
  have hp := shifted m hη hη' hl he
  have hr := separated hu hv hD' hD hm hη hη' (sq_sqrt (sub_nonneg.mpr hη')) (by positivity) hp
  apply hr.weaken
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_monotone
  have hlt : b < ((l:ℝ)+1)*(128*η) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  linarith
end LPPCP.Wide
