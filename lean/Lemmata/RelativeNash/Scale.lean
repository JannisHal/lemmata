module

public import Lemmata.RelativeNash.SignTail
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
Numerical estimates for the finite union bound. The common constant is
chosen for the full range of the two parameters, including h b² near zero.
-/

noncomputable section
namespace Lemmata.RelativeNash.Scaling
open Finset Real SignTail

def threshold (h : ℕ) (b : ℝ) : ℝ := (1/64) * log (1+h*b^2) / b^2

/-- Only use one term of the binomial expansion. -/
lemma choose_exp {h k : ℕ} (hkh : k ≤ h) {r : ℝ} (hr : 0 < r)
    (he : h = (k:ℝ) * r) : (h.choose k : ℝ) ≤ exp (k * (1+log r)) := by
  have hu : (r⁻¹)^k * (h.choose k : ℝ) ≤ (r⁻¹ + 1)^h := by
    rw [add_pow]
    have h₁ := Finset.single_le_sum (s := range (h+1))
      (f := fun m => (r⁻¹)^m * 1^(h-m) * (h.choose m : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_iff.mpr hkh))
    simpa only [one_pow, mul_one] using h₁
  have ht : (r⁻¹)^k * (h.choose k : ℝ) ≤ exp k := by
    refine hu.trans ((pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans_eq ?_)
    rw [← exp_nat_mul, he, mul_inv_cancel_right₀ hr.ne']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r⁻¹)^k)
  refine ht.trans_eq ?_
  rw [mul_add, mul_one, exp_add, exp_nat_mul, exp_log hr, inv_pow]
  field_simp

/-- With r=h/k and x=kb², the factor r grows fast enough to pay
for the exponential loss in the lower tail, even as x tends to zero. -/
lemma rates {r x : ℝ} (hx : 0 < x) (he : 64 * x ≤ log (1+r*x)) (hr : 0 < r) :
    64 ≤ r ∧ 2 * (1 + log r) < (r - 2) * exp (-(24*x+log 6)) := by
  have hr' : 64 * exp (32*x) ≤ r := by
    have hu := (le_log_iff_exp_le (by positivity : 0 < 1+r*x)).mp he
    have hl := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ 32*x)
    rw [sinh_eq] at hl
    have hm := mul_le_mul_of_nonneg_right hl (exp_pos (32*x)).le
    rw [div_mul_eq_mul_div, sub_mul, ← exp_add, ← exp_add, neg_add_cancel, exp_zero,
      show 32*x+32*x=64*x by ring] at hm
    apply le_of_mul_le_mul_right _ hx
    linarith only [hu, hm]
  have h64 : 64 ≤ r := by linarith only [hr', add_one_le_exp (32*x), hx]
  have hl := log_le_log (by positivity) hr'
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hl
  let y := log r - log 64
  have hy : 32*x ≤ y := by unfold y; linarith only [hl]
  let p := exp (-(24*x+log 6))
  have hp : (64:ℝ)/6 * (y/4+1) ≤ r*p := by
    calc
      _ ≤ 64/6 * exp (y/4) := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)
      _ = exp (log 64 - log 6 + y/4) := by
        rw [exp_add, exp_sub, exp_log (by norm_num), exp_log (by norm_num)]
      _ ≤ exp (log r + -(24*x + log 6)) :=
        exp_le_exp.mpr (by unfold y at *; linarith only [hy])
      _ = r*p := by rw [exp_add, exp_log hr]
  have hl64 : log 64 < 25/6 := by
    rw [show (64:ℝ) = 2^6 by norm_num, log_pow]
    push_cast; linarith only [log_two_lt_d9]
  have hp0 : 0 ≤ p := (exp_pos _).le
  refine ⟨h64, ?_⟩
  change _ < (r - 2) * p
  unfold y at hp hy
  linarith only [hp, mul_le_mul_of_nonneg_right h64 hp0, hy, hx, hl64]

lemma ratio {h k : ℕ} {b : ℝ} (hk : 0 < k) (hb : 0 < b) (ht : k ≤ threshold h b) :
    ∃ r : ℝ, (h:ℝ) = k*r ∧ 64 ≤ r ∧ 2 * (1+log r) < (r-2) * rate k b := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  let r : ℝ := h / (k:ℝ)
  have he : (h:ℝ) = k*r := (mul_div_cancel₀ _ hk0.ne').symm
  have ht' : 64 * (k*b^2) ≤ log (1+(h:ℝ)*b^2) := by
    rw [threshold, le_div_iff₀ (by positivity)] at ht
    linarith only [ht]
  have hr : 0 < r := by
    have hL := log_le_sub_one_of_pos (by positivity : 0 < 1+(h:ℝ)*b^2)
    have hpos : 0 < (h:ℝ)*b^2 := by linarith only [ht',hL,show 0 < (k:ℝ)*b^2 by positivity]
    exact div_pos (pos_of_mul_pos_left hpos (sq_nonneg _)) hk0
  rw [he, mul_right_comm (k:ℝ) r, mul_comm _ r] at ht'
  obtain ⟨hl,hu⟩ := rates (by positivity) ht' hr
  exact ⟨r, he, hl, by simpa only [rate, mul_assoc] using hu⟩

/-- Enough untested columns to beat both choices of k-subsets. -/
theorem union_bound {h k : ℕ} {b : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ht : k ≤ threshold h b) :
    k ≤ h ∧ (h.choose k : ℝ)^2 * exp (-rate k b) ^ (h-2*k) < 1 := by
  obtain ⟨r, he, h64, hr⟩ := ratio hk hb ht
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have h2k : 2*k ≤ h := by
    have h : 2*(k:ℝ) ≤ h := by linarith only [he, mul_le_mul_of_nonneg_left h64 hk0.le,hk0]
    exact_mod_cast h
  have hkh : k ≤ h := by omega
  have hx : 2 * (k:ℝ) * (1 + log r) < ((h-2*k : ℕ):ℝ) * rate k b := by
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat, he]
    linarith only [mul_lt_mul_of_pos_left hr hk0]
  refine ⟨hkh, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (choose_exp hkh (by linarith) he) 2)
    (by positivity)) ?_⟩
  rw [sq, ← exp_nat_mul, ← exp_add, ← exp_add, exp_lt_one_iff]
  linarith only [hx]

end Lemmata.RelativeNash.Scaling
