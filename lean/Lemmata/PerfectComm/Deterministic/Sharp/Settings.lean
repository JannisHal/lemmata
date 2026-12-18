module

public import Lemmata.PerfectComm.Deterministic.Sharp.Level

@[expose] public section

/-! The signed tests, the marked edges and the discount growth
fit the same choice of sampling parameters at every level. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j d : ℕ} {a b : ℝ}
namespace Level
variable {J L : ℕ}

theorem count (h : 28 ≤ J) (ord : n < 2^(2^J)) (i : ℕ) :
    Real.log ((2:ℝ)*(n+1)^((4*width J+12)*width J)) <
      ((2^draws J i:ℕ):ℝ)*(1/2^eps J i)^2 := by
  have le : (n:ℝ)+1 ≤ 2^(2^J) := by exact_mod_cast ord
  have ln : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have l := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at l
  have nl := l.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ln)
  have bd : 1+((4*width J+12)*width J)*2^J < (2:ℕ)^(J+2*bits J+5) := by
    have cap : 4*width J+12 ≤ 2^(3+bits J) := by
      have u : 12 ≤ width J := by unfold width; omega
      rw [pow_add]
      have := width_le J
      omega
    have up := Nat.mul_le_mul_right (2^J) (Nat.mul_le_mul cap (width_le J))
    rw [← pow_add,← pow_add] at up
    have eq : J+2*bits J+5 = 3+bits J+bits J+J+2 := by omega
    rw [eq,pow_add _ _ 2]
    have pos : 0 < (2:ℕ)^(3+bits J+bits J+J) := by positivity
    omega
  have eq : ((2^draws J i:ℕ):ℝ)*(1/2^eps J i)^2 = (2:ℝ)^(J+2*bits J+5) := by
    push_cast
    rw [div_pow,one_pow,mul_one_div,← pow_mul,
      show draws J i = J+2*bits J+5 + eps J i*2 by unfold draws eps; omega,pow_add]
    field_simp
  rw [eq,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  exact lt_of_le_of_lt (add_le_add ln (mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg _)))
    (by exact_mod_cast bd)

theorem settings (h : 28 ≤ J) (ord : n < 2^(2^J)) (i : ℕ) :
    (plan J i).Valid n := by
  have sz := bit_bound h
  have cap := width_real J
  refine ⟨validSlot h _,by simp only [plan]; positivity,by simp only [plan]; positivity,?_,
    by simp only [plan]; positivity,?_,count h ord i,by simp only [plan]; positivity,?_,?_⟩
  · simp only [plan]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num)
      (by unfold eps; omega))
  · simp only [plan,slot]
    push_cast
    have bound := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show draws J i + 2 + bits J + eps J i ≤ e J i-1 by unfold draws eps e; omega)
    rw [pow_add,pow_add,pow_add] at bound
    field_simp
    linarith only [bound,mul_le_mul_of_nonneg_left cap (by positivity :
      0 ≤ (2:ℝ)^draws J i*2^eps J i)]
  · exact (one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (by norm_num)
  · refine ⟨12 / (2:ℝ)^(bits J+8),by positivity,?_,?_⟩
    · simp only [plan,slot]
      rw [pow_add]
      field_simp
      linarith only [cap,Nat.cast_nonneg (α:=ℝ) (width J)]
    · simp only [plan,slot,anchor]
      rw [add_assoc,pow_add]
      exact le_of_eq (by field_simp)

end Level
end Lemmata.PerfectComm.StabGen.Sharp
