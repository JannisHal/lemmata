module

public import Lemmata.BoundedIndependence.HighRate.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Growth of the parameters of the explicit family: the grid sizes of consecutive levels have
bounded ratio, the exponent at level `n` is at least a constant times `K / (a h^{3/2})`, and
`a^3 h^{5/2}` is at most a constant times `(log N)^{5/2} (log log N)^3` once `2^h ≤ N`. -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.SplitMatroid.Power
open Real (exp log)
set_option linter.unusedSectionVars false
namespace HighRate
namespace Family

/-! ### Natural-number estimates -/

lemma log_succ_le (h : ℕ) (hh : 1 ≤ h) : Nat.log 2 (h + 1) ≤ Nat.log 2 h + 1 := by
  set L := Nat.log 2 (h + 1) with hL
  have h1 : 2 ^ L ≤ h + 1 := Nat.pow_log_le_self 2 (by omega)
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · omega
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [hL'] at h1 ⊢
  have h2 : 2 ^ L' ≤ h := by rw [pow_succ] at h1; omega
  have := Nat.le_log_of_pow_le (by norm_num) h2
  omega

lemma ratio_succ_le (n : ℕ) : ratio (n + 1) ≤ ratio n + 1 := by
  unfold ratio bits
  have := log_succ_le (n + 1) (by omega)
  omega

lemma ratio_le_bits (n : ℕ) (hn : 1 ≤ n) : ratio n ≤ bits n := by
  unfold ratio bits
  have : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (by omega)
  omega

lemma grid_succ_le (n : ℕ) :
    grid (ratio (n + 1)) (n + 1) ≤ 256 * nodeCount n * ratio n ^ 2 * bits n := by
  have ha := ratio_ge n
  have hs := ratio_succ_le n
  have h1 : ratio (n + 1) ≤ 2 * ratio n := by omega
  have h2 : bits (n + 1) ≤ 2 * bits n := by unfold bits; omega
  have h3 : nodeCount (n + 1) = 2 * nodeCount n := by unfold nodeCount bits; ring
  unfold grid len letters
  rw [h3]
  calc 2 * nodeCount n * (ratio (n + 1) * bits (n + 1)) * (16 * ratio (n + 1))
      ≤ 2 * nodeCount n * ((2 * ratio n) * (2 * bits n)) * (16 * (2 * ratio n)) := by
        gcongr
    _ = 256 * nodeCount n * ratio n ^ 2 * bits n := by ring

/-- For a fixed ratio the next grid is at most four times larger. -/
lemma grid_succ_le_fixed (a n : ℕ) : grid a (n + 1) ≤ 256 * nodeCount n * a ^ 2 * bits n := by
  have h2 : bits (n + 1) ≤ 2 * bits n := by unfold bits; omega
  have h3 : nodeCount (n + 1) = 2 * nodeCount n := by unfold nodeCount bits; ring
  unfold grid len letters
  rw [h3]
  calc 2 * nodeCount n * (a * bits (n + 1)) * (16 * a)
      ≤ 2 * nodeCount n * (a * (2 * bits n)) * (16 * a) := by gcongr
    _ ≤ 256 * nodeCount n * a ^ 2 * bits n := by
        have : 2 * nodeCount n * (a * (2 * bits n)) * (16 * a) = 64 * nodeCount n * a ^ 2 * bits n := by
          ring
        rw [this]; gcongr; norm_num

lemma four_sq_le (h : ℕ) (hh : 8 ≤ h) : 4 * h ^ 2 ≤ 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ 2 h]
    have e : (h + 1) ^ 2 = h ^ 2 + 2 * h + 1 := by ring
    have h2 : 8 * h ≤ h ^ 2 := by
      have : h ^ 2 = h * h := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hh
    omega

lemma cube_le (h : ℕ) (hh : 10 ≤ h) : h ^ 3 ≤ 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ 2 h]
    have e : (h + 1) ^ 3 = h ^ 3 + 3 * h ^ 2 + 3 * h + 1 := by ring
    have h2 : 10 * h ^ 2 ≤ h ^ 3 := by
      have : h ^ 3 = h * h ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hh
    have h3 : 10 * h ≤ h ^ 2 := by
      have : h ^ 2 = h * h := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hh
    omega

lemma quart_le (h : ℕ) (hh : 16 ≤ h) : h ^ 4 ≤ 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ 2 h]
    have e : (h + 1) ^ 4 = h ^ 4 + 4 * h ^ 3 + 6 * h ^ 2 + 4 * h + 1 := by ring
    have h1 : 16 * h ^ 3 ≤ h ^ 4 := by
      have : h ^ 4 = h * h ^ 3 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hh
    have h2 : 16 * h ^ 2 ≤ h ^ 3 := by
      have : h ^ 3 = h * h ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hh
    have h3 : 16 * h ≤ h ^ 2 := by
      have : h ^ 2 = h * h := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hh
    omega

/-! ### Real estimates -/

lemma half_ge {a : ℕ} (ha : 2 ≤ a) (n : ℕ) (hK : 8 * a ≤ nodeCount n) :
    (nodeCount n : ℝ) / (4 * a) ≤ half a n := by
  have har : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have h1 : (nodeCount n : ℝ) / a - 1 ≤ (degree a n : ℝ) := by
    have := Nat.lt_div_mul_add (a := nodeCount n) (b := a) (by omega)
    have h2 : (nodeCount n : ℝ) < degree a n * a + a := by exact_mod_cast this
    rw [div_sub_one har.ne', div_le_iff₀ har]; linarith
  have h2 : (degree a n : ℝ) / 2 - 1 ≤ (half a n : ℝ) := by
    have := Nat.lt_div_mul_add (a := degree a n) (b := 2) (by norm_num)
    have h3 : (degree a n : ℝ) < half a n * 2 + 2 := by exact_mod_cast this
    linarith
  have hK' : (8:ℝ) * a ≤ nodeCount n := by exact_mod_cast hK
  have h4 : (2:ℝ) ≤ (nodeCount n : ℝ) / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e : (nodeCount n : ℝ) / a = 4 * ((nodeCount n : ℝ) / (4 * a)) := by
    field_simp
  linarith

/-- The exponent is at least a constant times `K / (a h^{3/2})`. -/
lemma expo_ge {a : ℕ} (ha : 2 ≤ a) {β₀ : ℝ} (hβ : 0 ≤ β₀) (n : ℕ) (hK : 8 * a ≤ nodeCount n) :
    Rank.rate * (β₀ / 2)^(3/2:ℝ) * ((nodeCount n : ℝ) / (4 * a)) /
      (bits n : ℝ)^(3/2:ℝ) ≤ expo β₀ a n := by
  unfold expo
  have hb : (0:ℝ) < bits n := by positivity
  have e : (β₀ / (2 * bits n))^(3/2:ℝ) = (β₀ / 2)^(3/2:ℝ) / (bits n : ℝ)^(3/2:ℝ) := by
    rw [show β₀ / (2 * bits n) = (β₀ / 2) / bits n by field_simp,
      Real.div_rpow (by positivity) hb.le]
  rw [e]
  have hr := Rank.rate_pos
  have := half_ge ha n hK
  have hp : 0 ≤ Rank.rate * ((β₀ / 2)^(3/2:ℝ) / (bits n : ℝ)^(3/2:ℝ)) := by positivity
  calc Rank.rate * (β₀ / 2)^(3/2:ℝ) * ((nodeCount n : ℝ) / (4 * a)) / (bits n : ℝ)^(3/2:ℝ)
      = Rank.rate * ((β₀ / 2)^(3/2:ℝ) / (bits n : ℝ)^(3/2:ℝ)) *
          ((nodeCount n : ℝ) / (4 * a)) := by ring
    _ ≤ Rank.rate * ((β₀ / 2)^(3/2:ℝ) / (bits n : ℝ)^(3/2:ℝ)) * half a n :=
        mul_le_mul_of_nonneg_left this hp
    _ = Rank.rate * (β₀ / 2 / bits n * bits n / bits n * bits n / bits n)^(0:ℝ) *
          ((β₀ / 2)^(3/2:ℝ) / (bits n : ℝ)^(3/2:ℝ)) * half a n := by simp
    _ = Rank.rate * ((β₀ / 2)^(3/2:ℝ) / (bits n : ℝ)^(3/2:ℝ)) * half a n := by simp

/-- The normalized exponent at a ground set below the next grid size. -/
lemma expo_rate {a : ℕ} (ha : 2 ≤ a) {β₀ : ℝ} (hβ : 0 ≤ β₀) (n N : ℕ) (hK : 8 * a ≤ nodeCount n)
    (hN : 0 < N) (hNle : N ≤ 256 * nodeCount n * a ^ 2 * bits n) :
    Rank.rate * (β₀ / 2)^(3/2:ℝ) / (4096 * (a : ℝ)^3 * (bits n : ℝ)^(5/2:ℝ)) ≤
      expo β₀ a n / (4 * N) := by
  have har : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb : (0:ℝ) < bits n := by positivity
  have hK0 : (0:ℝ) < nodeCount n := by positivity
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hNle' : (N : ℝ) ≤ 256 * nodeCount n * (a : ℝ)^2 * bits n := by exact_mod_cast hNle
  have he := expo_ge ha hβ n hK
  have h52 : (bits n : ℝ)^(5/2:ℝ) = (bits n : ℝ)^(3/2:ℝ) * bits n := by
    rw [show (5/2:ℝ) = 3/2 + 1 by norm_num, Real.rpow_add hb, Real.rpow_one]
  have hr := Rank.rate_pos
  have hc : 0 ≤ Rank.rate * (β₀ / 2)^(3/2:ℝ) := by positivity
  have h32 : (0:ℝ) < (bits n : ℝ)^(3/2:ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc Rank.rate * (β₀ / 2)^(3/2:ℝ) * (4 * N)
      ≤ Rank.rate * (β₀ / 2)^(3/2:ℝ) * (4 * (256 * nodeCount n * (a : ℝ)^2 * bits n)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
    _ = (Rank.rate * (β₀ / 2)^(3/2:ℝ) * ((nodeCount n : ℝ) / (4 * a)) /
          (bits n : ℝ)^(3/2:ℝ)) * (4096 * (a : ℝ)^3 * (bits n : ℝ)^(5/2:ℝ)) := by
        rw [h52]; field_simp; ring
    _ ≤ expo β₀ a n * (4096 * (a : ℝ)^3 * (bits n : ℝ)^(5/2:ℝ)) :=
        mul_le_mul_of_nonneg_right he (by positivity)

/-- The bit length is at most twice the logarithm of any `N ≥ 2^h`. -/
lemma bits_le_log (n N : ℕ) (hN : nodeCount n ≤ N) : (bits n : ℝ) ≤ 2 * log N := by
  have h1 : (0:ℝ) < nodeCount n := by positivity
  have h2 : log (nodeCount n : ℝ) ≤ log N :=
    Real.log_le_log h1 (by exact_mod_cast hN)
  have h3 : log (nodeCount n : ℝ) = bits n * log 2 := by
    simp [nodeCount, Real.log_pow]
  have h4 := Real.log_two_gt_d9
  have hb : (0:ℝ) ≤ bits n := by positivity
  nlinarith

/-- The ratio `a = max 2 ⌊log₂ h⌋` is at most four times `log log N`. -/
lemma ratio_le_loglog (n N : ℕ) (hN : nodeCount n ≤ N) (hll : 1 ≤ log (log N)) :
    (ratio n : ℝ) ≤ 4 * log (log N) := by
  have hb := bits_le_log n N hN
  have hbpos : (0:ℝ) < bits n := by positivity
  have hlogN : 0 < log (N : ℝ) := lt_of_lt_of_le (by positivity) (by linarith : (bits n : ℝ) / 2 ≤ log N)
  -- ⌊log₂ h⌋ log 2 ≤ log h ≤ log 2 + log log N
  have h1 : (Nat.log 2 (bits n) : ℝ) * log 2 ≤ log (bits n : ℝ) := by
    have := Nat.pow_log_le_self 2 (show bits n ≠ 0 by simp)
    have h' : ((2 ^ Nat.log 2 (bits n) : ℕ) : ℝ) ≤ bits n := by exact_mod_cast this
    have := Real.log_le_log (by positivity) h'
    simpa [Real.log_pow] using this
  have h2 : log (bits n : ℝ) ≤ log 2 + log (log N) := by
    rw [← Real.log_mul (by norm_num) hlogN.ne']
    exact Real.log_le_log hbpos (by linarith)
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  have h5 : (Nat.log 2 (bits n) : ℝ) ≤ 4 * log (log N) - 0 := by
    have : (Nat.log 2 (bits n) : ℝ) * log 2 ≤ log 2 + log (log N) := h1.trans h2
    have hl : (0:ℝ) < log 2 := by linarith
    have : (Nat.log 2 (bits n) : ℝ) ≤ (log 2 + log (log N)) / log 2 := by
      rw [le_div_iff₀ hl]; linarith
    have : (log 2 + log (log N)) / log 2 ≤ 4 * log (log N) := by
      rw [div_le_iff₀ hl]; nlinarith
    linarith
  unfold ratio
  rw [Nat.cast_max]
  push_cast
  exact max_le (by linarith) (by linarith)

/-- The logarithmic factor of Theorem D.1. -/
def nearLog (N : ℕ) : ℝ := (log N)^(5/2:ℝ) * (log (log N))^3

lemma log_gt_one (N : ℕ) (hll : 1 ≤ log (log N)) : 1 < log (N:ℝ) := by
  have h0 : 0 ≤ log (N:ℝ) := Real.log_natCast_nonneg N
  by_contra h
  push Not at h
  have := Real.log_nonpos h0 h
  linarith

lemma nearLog_pos (N : ℕ) (hll : 1 ≤ log (log N)) : 0 < nearLog N := by
  have := log_gt_one N hll
  unfold nearLog; positivity

/-- `a^3 h^{5/2} ≤ 384 (log N)^{5/2} (log log N)^3`. -/
lemma params_le_nearLog (n N : ℕ) (hN : nodeCount n ≤ N) (hll : 1 ≤ log (log N)) :
    (ratio n : ℝ)^3 * (bits n : ℝ)^(5/2:ℝ) ≤ 384 * nearLog N := by
  have ha := ratio_le_loglog n N hN hll
  have hb := bits_le_log n N hN
  have ha0 : (0:ℝ) ≤ ratio n := by positivity
  have hb0 : (0:ℝ) ≤ bits n := by positivity
  have hlogN : 0 ≤ log (N : ℝ) := by
    have : (0:ℝ) < bits n := by positivity
    linarith
  have h1 : (ratio n : ℝ)^3 ≤ (4 * log (log N))^3 := pow_le_pow_left₀ ha0 ha 3
  have h2 : (bits n : ℝ)^(5/2:ℝ) ≤ (2 * log N)^(5/2:ℝ) :=
    Real.rpow_le_rpow hb0 hb (by norm_num)
  have h3 : (2 * log (N:ℝ))^(5/2:ℝ) = 2^(5/2:ℝ) * (log N)^(5/2:ℝ) :=
    Real.mul_rpow (by norm_num) hlogN
  have h4 : (2:ℝ)^(5/2:ℝ) ≤ 6 := by
    have : (2:ℝ)^(5/2:ℝ) = 4 * Real.sqrt 2 := by
      rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    rw [this]
    have : Real.sqrt 2 ≤ 3/2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have h5 : 0 ≤ (log N : ℝ)^(5/2:ℝ) := by positivity
  have h6 : 0 ≤ (log (log N) : ℝ)^3 := by positivity
  unfold nearLog
  calc (ratio n : ℝ)^3 * (bits n : ℝ)^(5/2:ℝ)
      ≤ (4 * log (log N))^3 * (2 * log N)^(5/2:ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 64 * (log (log N))^3 * (2^(5/2:ℝ) * (log N)^(5/2:ℝ)) := by rw [h3]; ring
    _ ≤ 64 * (log (log N))^3 * (6 * (log N)^(5/2:ℝ)) := by gcongr
    _ = 384 * ((log N)^(5/2:ℝ) * (log (log N))^3) := by ring

end Family
end HighRate
