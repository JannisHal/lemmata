module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Explicit

/-! Absorb all serialization losses. In particular we get the originally
targeted powers 1/7 and 1/14, without an external coding theorem. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
open scoped Topology
namespace LPPCP.Bases.RS
variable {γ a r : ℝ}

lemma length_eq (n : ℕ) : (M n:ℝ) = 192 * H n * K n := by
  unfold M length; push_cast; ring

lemma largeK (ha : 0 < a) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 192 * (H n:ℝ)^10 ≤ γ * (K n:ℝ)^a := by
  have ht := (small (show 0 < a/5 by positivity)).pow 5
  rw [zero_pow (by decide : 5 ≠ 0)] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < γ/192 by positivity))] with n hn
  have hk : 0 < (K n:ℝ) := by unfold K; positivity
  change ((H n:ℝ)^2 * (K n:ℝ)^(-(a/5)))^5 < γ/192 at hn
  rw [mul_pow,← pow_mul,← rpow_mul_natCast hk.le,show -(a/5)*(↑(5:ℕ):ℝ) = -a by push_cast; ring,
    rpow_neg hk.le,← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by norm_num)] at hn
  rw [mul_comm _ 192,show 2*5 = (10:ℕ) by rfl] at hn
  exact hn.le

lemma large (ha : 0 < a) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 192 * (H n:ℝ)^10 ≤ γ * (M n:ℝ)^a := by
  filter_upwards [largeK ha hγ] with n hn
  have hk : 0 < (K n:ℝ) := by unfold K; positivity
  have hm : (K n:ℝ) ≤ M n := by
    rw [length_eq]; exact le_mul_of_one_le_left hk.le (by unfold H; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hn.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hk.le hm ha.le) hγ.le)

lemma below (hγ : 0 < γ) (_ha : 0 ≤ a) (ha' : a ≤ 1/22) :
    ∀ᶠ n : ℕ in atTop, threshold (H n) (K n) ≤ γ * (M n:ℝ)^(-a) := by
  filter_upwards [(small (by linarith : 0 < 3/44 - a)).eventually
    (gt_mem_nhds (show 0 < γ/192 by positivity))] with n hn
  have hk : 0 < (K n:ℝ) := by unfold K; positivity
  have hh : 1 ≤ (H n:ℝ) := by unfold H; norm_cast; omega
  have hm : 0 < (M n:ℝ) := by exact_mod_cast size_pos n
  have hh' : 1 ≤ 192*(H n:ℝ) := by linarith
  change (H n:ℝ)^2 * (K n:ℝ)^(-(3/44-a)) < γ/192 at hn
  rw [rpow_neg hm.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),length_eq,mul_rpow (by positivity) hk.le]
  calc
    _ ≤ threshold (H n) (K n) * (192*(H n:ℝ) * (K n:ℝ)^a) := by
      have hp := rpow_le_rpow_of_exponent_le hh' (show a ≤ 1 by linarith)
      rw [rpow_one] at hp; unfold threshold; gcongr
    _ = 192*((H n:ℝ)^2 * (K n:ℝ)^(-(3/44-a))) := by
      rw [show -(3/44-a) = -(3/44:ℝ)+a by ring,rpow_add hk]; unfold threshold; ring
    _ ≤ _ := by linarith only [hn]

lemma dominate (hγ : 0 < γ) (hr : 6*r < 1-9*a) :
    ∀ᶠ n : ℕ in atTop, ∀ η, γ * (M n:ℝ)^(-a) ≤ η → (M n:ℝ)^r ≤ rate (H n) (K n) η := by
  filter_upwards [large (by linarith : 0 < 1-9*a-6*r) (show 0 < γ^9 by positivity)] with n hn
  intro η he
  have hk : 0 < (K n:ℝ) := by unfold K; positivity
  have hh : 0 < (H n:ℝ) := by unfold H; positivity
  have hm : 0 < (M n:ℝ) := by exact_mod_cast size_pos n
  have hp := lt_of_lt_of_le (by positivity) he
  unfold rate
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hm.le,← rpow_mul_natCast (by positivity : 0 ≤ (K n:ℝ)*(η/H n)^9)]
  rw [show (1/6:ℝ)*(↑(6:ℕ):ℝ) = 1 by norm_num,rpow_one,Nat.cast_ofNat]
  have hw : (192*(H n:ℝ)^10)*(M n:ℝ)^(r*6) ≤ γ^9 * ((M n:ℝ)^(-a))^9 * M n := by
    apply le_trans (mul_le_mul_of_nonneg_right hn (rpow_nonneg hm.le (r*6)))
    apply le_of_eq; rw [mul_assoc,← rpow_add hm,← rpow_mul_natCast hm.le,mul_assoc,← rpow_add_one hm.ne']
    congr 2; push_cast; ring
  have hg := pow_le_pow_left₀ (by positivity) he 9
  rw [mul_pow] at hg
  have hb := hw.trans (mul_le_mul_of_nonneg_right hg hm.le)
  conv_rhs at hb => rw [length_eq]
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hh
  linarith only [hb]

/-- The two code tables, matroid, and column set are fixed independently of
all positive certificate choices. Only the radius changes the matroid. -/
theorem power (hγ : 0 < γ) (ha : 0 ≤ a) (ha' : a ≤ 1/22) (hr : 6*r < 1-9*a) :
    ∀ᶠ n : ℕ in atTop, ∀ d (hd : d ≤ D n) (η : ℝ), γ * (M n:ℝ)^(-a) ≤ η → η ≤ 1 →
    Requires (gap (instanceAt n d hd).M (price n) (M n) η) (exp ((M n:ℝ)^r/8192)) := by
  filter_upwards [all_radii,below hγ ha ha',dominate hγ hr] with n hn hu hv
  intro d hd η he he' I V _ _ _ P
  exact le_trans (exp_monotone (div_le_div_of_nonneg_right (hv η he) (by norm_num)))
    (hn d hd η (hu.trans he) he' I V P)

/-- In particular any fixed exponent below 1/6 works at a constant shift. -/
theorem fixed (hγ : 0 < γ) (hγ' : γ ≤ 1/16) (hr : r < 1/6) :
    ∀ᶠ n : ℕ in atTop, Requires (gap (family n).M (price n) (M n) γ) (exp ((M n:ℝ)^r/8192)) := by
  filter_upwards [power hγ (le_refl (0:ℝ)) (by norm_num) (by linarith : 6*r < 1-9*0)] with n hn
  exact hn _ le_rfl _ (by simp) (by linarith)

/-- An efficiently decodable family at vanishing normalized minimum. -/
theorem vanishing {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let d := nearDistance (1/22) (M n)
    0 < d ∧ ∃ hd : d ≤ D n,
      Requires (gap (instanceAt n d hd).M (price n) (M n) (ρ * ((d:ℝ)/M n)))
        (exp ((M n:ℝ)^(1/14:ℝ)/8192)) := by
  filter_upwards [ground_growth.eventually (near_bounds (by norm_num : (0:ℝ) < 1/22) (by norm_num)
    (by norm_num : (0:ℝ) < 1/16)),power (half_pos hρ) (by norm_num : (0:ℝ) ≤ 1/22) le_rfl
      (by norm_num : (6:ℝ)*(1/14) < 1-9*(1/22))] with n hn hb
  intro d
  obtain ⟨hl,he,hu⟩ := hn
  have hm : 0 < (M n:ℝ) := by exact_mod_cast size_pos n
  have hd : (d:ℝ) < D n := by
    have hs := (div_eq_iff hm.ne').mp (frac n); exact lt_of_lt_of_eq hu hs.symm
  refine ⟨by exact_mod_cast hl,Nat.le_of_lt (by exact_mod_cast hd),hb _ _ _ ?_ ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left he hρ.le]
  · apply le_trans (mul_le_of_le_one_left (by positivity) hρ')
    exact (div_le_one hm).mpr (by linarith only [hu,hm])

end LPPCP.Bases.RS
