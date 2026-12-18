module

public import Lemmata.PerfectComm.Separator.Charge
public import Lemmata.PerfectComm.Separator.Subsets
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp

/-! All numerical bounds hold on the entire indicated range. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator.Fast
open Classical
variable {V A : Type} {G : SimpleGraph V} {n : ℕ}

def budget (n : ℕ) := (n^2 + 12) / 13

def eta (n : ℕ) : ℝ := 9 / (8 * (n:ℝ)^12)

def rate (n : ℕ) : ℝ := 1 / (n:ℝ)^2

lemma late_size [Finite V] [Finite A] (nv : Nat.card V = n) (hn : 2^20 ≤ n)
    (L : A → Set V) {J : Set A} (sz : J.ncard ≤ n^2/2) :
    2*(late G L J).ncard ≤ n^8 := by
  have h := late_le G L J
  rw [nv] at h
  have a : 100 ≤ n := by omega
  have b : 100*n ≤ n^2 := by nlinarith
  have c : 100*n ≤ n^3 := b.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have t : 5*(few V 3).ncard ≤ n^3 := by
    simpa [few,nv] using small_three (Set.univ : Set V) (by rw [Set.ncard_univ,nv]; omega)
  have d : 10*(n+n^3) ≤ 11*n^3 := by omega
  have e : 10*(n*(n+1)+(J.ncard+1)) ≤ 16*n^2 := by
    have : 2*J.ncard ≤ n^2 := by omega
    nlinarith
  nlinarith only [h,Nat.mul_le_mul d (Nat.mul_le_mul t e),Nat.zero_le (n^8)]

lemma product_lt (hn : 2^20 ≤ n) {a b : ℕ} (h : a+b ≤ n^2) :
    3*((a+budget n+n)*(b+budget n+n)) < n^4 := by
  have z : 2600*n+2400 ≤ n^2 := by nlinarith
  have sum : 1300*((a+budget n+n)+(b+budget n+n)) ≤ 1501*n^2 := by
    unfold budget; omega
  have pos : 0 < n^4 := Nat.pow_pos (by omega)
  nlinarith only [Nat.pow_le_pow_left sum 2,pos,
    four_mul_le_sq_add (a+budget n+n) (b+budget n+n)]

lemma rate_le (hn : 2^20 ≤ n) : rate n ≤ 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h) |>.trans_eq (by norm_num)

lemma first_size (hn : 2^20 ≤ n) {k : ℕ} (hk : 100*k ≤ 26*n^12) :
    (k:ℝ)*eta n ≤ 117/400 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : 100*(k:ℝ) ≤ 26*(n:ℝ)^12 := by exact_mod_cast hk
  unfold eta
  field_simp
  linarith

lemma second_size (hn : 2^20 ≤ n) {k : ℕ} (hk : 2*k ≤ n^8) :
    (k:ℝ)*eta n ≤ (rate n)^2 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : 2*(k:ℝ) ≤ (n:ℝ)^8 := by exact_mod_cast hk
  unfold rate eta
  field_simp
  linarith

lemma tail_bound (hn : 2^20 ≤ n) :
    rate n ^ budget n * (1+rate n)^(2*n^4) ≤ 1/1000 := by
  have nh : (2:ℝ)^20 ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have small : rate n ≤ Real.exp (-27) := by
    rw [Real.exp_neg,rate,← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    calc
      Real.exp 27 = Real.exp 1 ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (11/4:ℝ)^27 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ ((2:ℝ)^20)^2 := by norm_num
      _ ≤ (n:ℝ)^2 := pow_le_pow_left₀ (by norm_num) nh _
  have ratepos : 0 ≤ rate n := by unfold rate; positivity
  have expo : ((budget n):ℝ)*(-27) + ((2*n^4:ℕ):ℝ)*rate n ≤ -1000 := by
    have hb : (n:ℝ)^2 ≤ 13*(budget n:ℝ) := by
      exact_mod_cast (show n^2 ≤ 13*budget n by unfold budget; omega)
    have eq : ((2*n^4:ℕ):ℝ)*rate n = 2*(n:ℝ)^2 := by
      unfold rate; push_cast; field_simp
    rw [eq]
    nlinarith
  calc
    _ ≤ Real.exp (-27) ^ budget n * Real.exp (rate n) ^ (2*n^4) := by
      exact mul_le_mul (pow_le_pow_left₀ ratepos small _)
        (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (rate n)]) _)
        (by positivity) (by positivity)
    _ ≤ Real.exp (-1000) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
      exact Real.exp_le_exp.mpr expo
    _ ≤ 1/1000 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1000])

end Lemmata.PerfectComm.Separator.Fast
