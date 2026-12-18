module

public import Lemmata.PerfectComm.Deterministic.Scale

@[expose] public section

/-! Explicit powers of two for a reserve-free merge. Here k = m 2^i,
a = 4·2^i. The large constants let us use a single scale for all the
boundary levels and independent rounding in the two orientations. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Params
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable {a k m t n L : ℕ}

def plan (m a k : ℕ) : Plan :=
  ⟨⟨m,16*k*2^(2*a+2*m),16*k,2*a+4*m,512*k,1/2^(2*a+2*m)⟩,
    2^(32*k),1/2^(12*k),1/2^(128*k),1/2^(2*a)⟩

theorem pow16 (hm : 16 ≤ m) : 16*m+1 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

structure Bounds (n m a k : ℕ) : Prop where
  width : 16 ≤ m
  order : n < 2^(2^(2*m))
  span : m ≤ k
  value : a ≤ k
  index : 16*k+1 ≤ 2^(2*m)

theorem index {i : ℕ} (hm : 16 ≤ m) (hi : i ≤ m) :
    16*(m*2^i)+1 ≤ 2^(2*m) := by
  rw [two_mul,pow_add]
  have bd := Nat.mul_le_mul (pow16 hm) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi)
  have pos : 1 ≤ (2:ℕ)^i := Nat.one_le_pow _ _ (by decide)
  linarith only [pos,bd]

theorem Bounds.slot (h : Bounds n m a k) : (plan m a k).cfg.Valid := by
  have pm := h.width
  have mk := h.span
  have small : 16*k*2^(2*a+2*m)+1 ≤ 2^(2*a+4*m) := by
    have big := Nat.mul_le_mul_right (2^(2*a+2*m)) h.index
    have pos := Nat.one_le_pow (2*a+2*m) 2 (by decide)
    rw [← pow_add] at big
    rw [show 2*a+4*m=2*m+(2*a+2*m) by omega]
    linarith only [big,pos]
  refine ⟨by simp [plan]; omega,by simp [plan]; omega,by simp [plan]; omega,small,
    by simp only [plan]; positivity,?_,?_⟩
  · exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans
      (by norm_num : (1:ℝ)/1 ≤ 1)
  · simp only [plan]
    push_cast
    exact le_of_eq (by field_simp)

theorem Bounds.log_count (h : Bounds n m a k) :
    Real.log ((2:ℝ)*(n+1)^((4*m+12)*m)) < ((2^(32*k):ℕ):ℝ)*(1/2^(12*k))^2 := by
  have pm := h.width
  have mk := h.span
  have le : (n:ℝ)+1 ≤ 2^(2^(2*m)) := by exact_mod_cast h.order
  have pos : (0:ℝ) < n+1 := by positivity
  have ln : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have l := Real.log_le_log pos le
  rw [Real.log_pow] at l
  have nl := l.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ln)
  have bd : 1+((4*m+12)*m)*2^(2*m) < (2:ℕ)^(8*k) := by
    have x : 4*m+12 ≤ 2^m := by have := pow16 pm; omega
    have y : m ≤ 2^m := (Nat.lt_two_pow_self (n:=m)).le
    have v := Nat.mul_le_mul_right (2^(2*m)) (Nat.mul_le_mul x y)
    rw [← pow_add,← pow_add] at v
    have u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show m+m+2*m+2 ≤ 8*k by omega)
    rw [pow_add _ _ 2] at u
    have big : 0 < (2:ℕ)^(m+m+2*m) := by positivity
    omega
  have eq : ((2^(32*k):ℕ):ℝ)*(1/2^(12*k))^2 = (2:ℝ)^(8*k) := by
    push_cast
    rw [div_pow,one_pow,mul_one_div,← pow_mul,
      show 32*k = 8*k + (12*k)*2 by omega,pow_add]
    field_simp
  rw [eq,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  exact lt_of_le_of_lt (add_le_add ln (mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg _)))
    (by exact_mod_cast bd)

theorem Bounds.valid (h : Bounds n m a k) : (plan m a k).Valid n := by
  have pm := h.width
  have mk := h.span
  have m2 : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  have small : 17*(m:ℝ) ≤ 2^(2*m) := by
    have b := pow16 pm
    have bd := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show m+1 ≤ 2*m by omega)
    rw [pow_succ] at bd
    exact_mod_cast (by omega : 17*m ≤ 2^(2*m))
  refine ⟨h.slot,by simp only [plan]; positivity,by simp only [plan]; positivity,?_,
    by simp only [plan]; positivity,?_,h.log_count,by simp only [plan]; positivity,?_,?_⟩
  · simp only [plan]
    exact one_div_le_one_div_of_le (by norm_num)
      ((pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  · simp only [plan]
    push_cast
    have bd := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 32*k+2+m+12*k ≤ 128*k by omega)
    rw [pow_add,pow_add,pow_add] at bd
    field_simp
    linarith only [bd,mul_le_mul_of_nonneg_left m2 (by positivity :
      0 ≤ (2:ℝ)^(32*k)*2^(12*k))]
  · simp only [plan]
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
      (by norm_num)
  · refine ⟨12 / (2:ℝ)^(2*m),by positivity,?_,?_⟩
    · simp only [plan]
      have h204 : 204*m ≤ (2:ℕ)^(2*m) := by
        have b := pow16 pm
        have bd := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show m+4 ≤ 2*m by omega)
        rw [pow_add _ _ 4] at bd
        omega
      field_simp
      linarith only [show 204*(m:ℝ) ≤ 2^(2*m) by exact_mod_cast h204]
    · simp only [plan]
      rw [pow_add]
      exact le_of_eq (by field_simp)



theorem scale_down {x : ℝ} {a b d : ℕ} (u : x ≤ 2^a) (s : a+b ≤ d) :
    x / 2^d ≤ 1 / (2:ℝ)^b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right u (by positivity)).trans
    ((pow_add ..).symm.le.trans (pow_le_pow_right₀ (by norm_num) s))

theorem Bounds.error (h : Bounds n m a k) (time : t ≤ 3*k) :
    (plan m a k).error ≤ 1 / (2:ℝ)^(2*t) := by
  have pm := h.width
  have mk := h.span
  have ak := h.value
  have m2 : (m:ℝ) ≤ 2^k := by
    exact_mod_cast mk.trans (Nat.lt_two_pow_self (n:=k)).le
  let s := (plan m a k).cfg.s
  have s6 : (s:ℝ) ≤ 2^(6*k) := by
    have le : s ≤ (2:ℕ)^(6*k) := by
      apply (Nat.mul_le_mul_right _ (show 16*k ≤ 2^(2*m) by have := h.index; omega)).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast le
  have part (x : ℕ) (u : x ≤ 24) : (x:ℝ) ≤ 2^k := by
    have bd := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ k by omega)
    exact_mod_cast (show x ≤ (2:ℕ)^k by omega)
  have ex : 12*(m:ℝ)^2*s^3 ≤ 2^(21*k) := by
    have hh : (12:ℝ) ≤ 2^k := by exact_mod_cast (part 12 (by decide))
    apply (mul_le_mul (mul_le_mul hh (pow_le_pow_left₀ (by positivity) m2 2)
      (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) s6 3)
      (by positivity) (by positivity)).trans_eq
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  have ht : 24*(m:ℝ) ≤ 2^(k+k) := by
    rw [pow_add]
    exact mul_le_mul (by exact_mod_cast part 24 le_rfl) m2 (by positivity) (by positivity)
  have h₁ := scale_down (by exact_mod_cast (part 9 (by decide)) : (9:ℝ) ≤ 2^k)
    (show k+10*k ≤ 12*k by omega)
  have h₂ := scale_down m2 (show k+10*k ≤ 16*k by omega)
  have h₃ := scale_down ex (show 21*k+10*k ≤ 128*k by omega)
  have h₄ := scale_down ht (show k+k+10*k ≤ 512*k by omega)
  have total := scale_down (by norm_num : (4:ℝ) ≤ 2^2) (show 2+2*t ≤ 10*k by omega)
  calc
    (plan m a k).error =
        9 / (2:ℝ)^(12*k) + m / 2^(16*k) +
          12*m^2*s^3 / 2^(128*k) + 24*m / 2^(512*k) := by
      unfold Plan.error Slot.allowance Slot.tol
      dsimp only [s,plan]
      ring
    _ ≤ 4 / (2:ℝ)^(10*k) := (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by ring)
    _ ≤ _ := total

theorem price (m a k : ℕ) :
    (plan m a k).price = 16*m^2*a + 32*m^3 + 23552*m*k := by
  simp only [Plan.price,Slot.bits,plan]
  ring

end Lemmata.PerfectComm.StabGen.Params
