module

public import Lemmata.PerfectComm.Paper.Det.Charge
public import Lemmata.PerfectComm.Paper.Progress

@[expose] public section

/-! Exact sample size, tolerance and color-step parameters. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open StabGen
variable {n m a t b J L e' : ℕ}

def k (t b : ℕ) := intermediate t b + 2
def capacity (a t b : ℕ) := k t b * 2^(2*a+b+10)
def ell (a t b : ℕ) := Nat.clog 2 (capacity a t b + 1)
def draws (t J b : ℕ) := 2^(4*t+J+2*b+24)
def scheme (m a t b J e' : ℕ) : Plan :=
  ⟨⟨m,capacity a t b,k t b,ell a t b,e',1 / 2^(2*a+b+10)⟩,
    draws t J b,1 / 2^(2*t+8),5 / 2^(sparsity t b),1 / 2^(2*a)⟩

lemma cap_pos (a t b : ℕ) : 0 < capacity a t b := by
  unfold capacity k
  positivity

lemma ell_pos (a t b : ℕ) : 0 < ell a t b := by
  have up : capacity a t b + 1 ≤ 2^ell a t b := Nat.le_pow_clog (by decide) _
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at up
  have := cap_pos a t b
  omega

lemma slot_valid (pm : 1 ≤ m) (pe : 1 ≤ e') (a t b J : ℕ) :
    (scheme m a t b J e').cfg.Valid := by
  simp only [scheme,Slot.Valid]
  refine ⟨pm,ell_pos a t b,pe,Nat.le_pow_clog (by decide : 1 < 2) (capacity a t b+1),by positivity,?_,?_⟩
  · exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  · simp only [capacity]
    push_cast
    exact le_of_eq (by field_simp)

lemma tests_bound (mb : m ≤ 2^b) (lj : L < 2^J) :
    1+((4*m+10)*(2*m))*L < 2^(J+2*b+8) := by
  have wide : 4*m+10 ≤ 14*2^b := by have := Nat.one_le_pow b 2 (by decide); omega
  have bound := Nat.mul_le_mul (Nat.mul_le_mul wide (Nat.mul_le_mul_left 2 mb)) lj.le
  rw [pow_add,pow_add,mul_comm 2 b,pow_mul 2 b]
  have pos : 0 < (2:ℕ)^J*(2^b)^2 := by positivity
  linarith only [bound,pos]

lemma log_count (mb : m ≤ 2^b) (nl : n < 2^L) (lj : L < 2^J) (t : ℕ) :
    Real.log ((2:ℝ)*(n+1)^((4*m+10)*(2*m))) < (draws t J b:ℝ)*(1/2^(2*t+8))^2 := by
  have le : (n:ℝ)+1 ≤ 2^L := by exact_mod_cast nl
  have ln : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have l := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at l
  have nl' := l.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ln)
  have eq : (draws t J b:ℝ)*(1/2^(2*t+8))^2 = (2:ℝ)^(J+2*b+8) := by
    unfold draws
    push_cast
    rw [div_pow,one_pow,mul_one_div,← pow_mul,
      show 4*t+J+2*b+24 = J+2*b+8 + (2*t+8)*2 by omega,pow_add]
    field_simp
  rw [eq,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  exact lt_of_le_of_lt (add_le_add ln (mul_le_mul_of_nonneg_left nl' (Nat.cast_nonneg _)))
    (by exact_mod_cast tests_bound mb lj)

lemma allowed (mb : m ≤ 2^b) (jt : J ≤ 2*t) :
    (draws t J b:ℝ) * (4*m*(5/2^(sparsity t b))) ≤ 1 / 2^(2*t+8) := by
  have size : (m:ℝ) ≤ 2^b := by exact_mod_cast mb
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show (4*t+J+2*b+24)+b+(2*t+8)+5 ≤ sparsity t b by unfold sparsity; omega)
  rw [pow_add _ _ 5,pow_add _ _ (2*t+8),pow_add _ _ b] at cap
  unfold draws
  push_cast
  field_simp
  have nn : 0 ≤ (2:ℝ)^(4*t+J+2*b+24)*2^(2*t+8) := by positivity
  linarith only [cap,mul_le_mul_of_nonneg_left size nn,
    mul_nonneg nn (show 0 ≤ (2:ℝ)^b by positivity)]

lemma valid (pm : 1 ≤ m) (pe : 1 ≤ e') (mb : m ≤ 2^b)
    (nl : n < 2^L) (lj : L < 2^J) (jt : J ≤ 2*t) (a : ℕ) :
    Valid (scheme m a t b J e') n := by
  have step : 0 < k t b := by unfold k; omega
  refine ⟨slot_valid pm pe a t b J,step,by simp only [scheme,draws]; positivity,
    by simp only [scheme]; positivity,?_,by simp only [scheme]; positivity,allowed mb jt,
    log_count mb nl lj t,by simp only [scheme]; positivity,?_,?_⟩
  · simp only [scheme]
    exact one_div_le_one_div_of_le (by norm_num)
      ((pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  · exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  · refine ⟨10 / (2:ℝ)^(b+10),by positivity,?_,?_⟩
    · simp only [scheme]
      rw [pow_add]
      field_simp
      linarith only [show (m:ℝ) ≤ 2^b by exact_mod_cast mb,show 0 ≤ (2:ℝ)^b by positivity]
    · simp only [scheme]
      rw [add_assoc (2*a),pow_add]
      exact le_of_eq (by field_simp)

end Lemmata.PerfectComm.Paper.Det
