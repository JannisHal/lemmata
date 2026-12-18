module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Correction

/-! Absorb the quadratic rank correction and the prefactor simultaneously,
retaining the full exponent `(k (η/h)^9)^(1/6)` rather than a smaller power.
The cutoff on η tends to zero and includes the vanishing-gap application. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
namespace LPPCP.Bases.RS

def rate (h k : ℕ) (η : ℝ) : ℝ := ((k:ℝ) * (η/h)^9)^(1/6:ℝ)

def threshold (h k : ℕ) := (h:ℝ) * (k:ℝ)^(-(3/44):ℝ)

lemma rate_lower {h k : ℕ} {η : ℝ} (hh : 0 < h) (hk : 0 < k) (he : threshold h k ≤ η) :
    (k:ℝ)^(1/28:ℝ) ≤ rate h k η ∧ 1 ≤ (η/h)*k := by
  have hk' : (0:ℝ) < k := by positivity
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (k:ℝ)^(-(3/44):ℝ) ≤ η/h := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  constructor
  · unfold rate
    calc
      _ ≤ ((k:ℝ) * ((k:ℝ)^(-(3/44):ℝ))^9)^(1/6:ℝ) := by
        rw [← rpow_mul_natCast hk'.le,mul_comm,← rpow_add_one hk'.ne',← rpow_mul hk'.le]
        exact rpow_le_rpow_of_exponent_le hp (by norm_num)
      _ ≤ _ := by gcongr
  · apply le_trans _ (mul_le_mul_of_nonneg_right hu hk'.le)
    rw [← rpow_add_one hk'.ne']; exact one_le_rpow hp (by norm_num)

lemma absorb {K s z : ℝ} (hk : 1 ≤ K) (hs : 112*K^3 ≤ exp (s/8192)) (hz : 1 ≤ z*K) :
    exp (s/8192) ≤ z/8 * exp (s/4096) - 12*K^2 - 1 := by
  let E := exp (s/8192)
  have hk' : 0 < K := by linarith
  have hk2 : 1 ≤ K^2 := one_le_pow₀ hk
  have hk3 : K^2 ≤ K^3 := pow_le_pow_right₀ hk (by decide : 2 ≤ 3)
  have hE : 112*K^3 ≤ E := hs
  have hz' : 16 ≤ z*E := by
    have hl : 16*K ≤ E := by nlinarith only [hE,hk3,hk,sq_nonneg (K-1)]
    have hp : 0 ≤ z := nonneg_of_mul_nonneg_left (by linarith) hk'
    linarith only [hz,mul_le_mul_of_nonneg_left hl hp]
  rw [show s/4096 = s/8192+s/8192 by ring,exp_add]
  change E ≤ z/8*(E*E) - 12*K^2 - 1
  linarith only [hk2,hk3,hE,mul_le_mul_of_nonneg_right hz' (show 0 ≤ E from (exp_pos _).le)]

/-- The matroid and the oracle are fixed before the choice of `η`. -/
theorem bound : ∀ᶠ k : ℕ in atTop, ∀ {h d : ℕ} {F : Type} [Field F] [Fintype F]
    {v : Fin (3*k) ↪ F} {u : F → Cube (64*h)} (Q : Model v u d), Separated u →
    d ≤ 12*h*k → 0 < h → Fintype.card F = 2^h → Fintype.card F ≤ 4*k →
    ∀ η : ℝ, threshold h k ≤ η → η ≤ 1 →
    Requires (gap Q.M (centers (row v u)) (length h k) η) (exp (rate h k η / 8192)) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/28)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (eventually_ge_atTop 512),
    exponential_absorbs (by norm_num : (0:ℝ) < 1/28) (by norm_num : (0:ℝ) < 1/8192)
      (by norm_num : (0:ℝ) < 112)] with k hk hb he
  intro h d F _ _ v u Q hu hd hh hc hc' η hη hη'
  have hp : 0 < η := lt_of_lt_of_le (by unfold threshold; positivity) hη
  obtain ⟨hl,hz⟩ := rate_lower hh hk hη
  have hs : 512 ≤ rate h k η := le_trans hb hl
  have hpow : rate h k η ^ 6 ≤ k * (η/h)^9 := by
    unfold rate; rw [← rpow_mul_natCast (by positivity)]; norm_num
  have hE : 112*(k:ℝ)^3 ≤ exp (rate h k η/8192) := by
    apply le_trans (le_trans (le_add_of_nonneg_left (exp_pos _).le) he)
    exact exp_monotone (by linarith only [hl])
  have hq : (Fintype.card F:ℝ) ≤ 4*(k:ℝ) := by exact_mod_cast hc'
  intro I V _ _ _ P
  apply le_trans _ (finite_bound Q hu hd hh hk hc hp hη' hs hpow I V P)
  apply le_trans (absorb (by exact_mod_cast hk) hE hz)
  push_cast; linarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) k)]

end LPPCP.Bases.RS
