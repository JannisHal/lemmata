module

public import Lemmata.PerfectComm.Deterministic.Sharp.Settings

@[expose] public section

/-! The sum of sampling, anchor and cover errors is at most 2^(-4 J 2^i). -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j d : ℕ} {a b : ℝ}
namespace Level
variable {J L : ℕ}

theorem error (h : 28 ≤ J) (i : ℕ) :
    (plan J i).error ≤ 1 / (2:ℝ)^(2*t J i) := by
  let m := width J
  let s := (plan J i).cfg.s
  let b := bits J
  let z := block J i
  have sm : 2*b + 5 ≤ J := bit_bound h
  have lj : J ≤ z := large _ _
  have ly : 28*2^i ≤ z := scale h i
  have growth : i < 2^i := Nat.lt_two_pow_self
  have m2 : (m:ℝ) ≤ 2^b := width_real J
  have s2 : (s:ℝ) ≤ 2^r J i := by
    have le : s ≤ (2:ℕ)^r J i := (Nat.le_succ s).trans (capacity h i)
    exact_mod_cast le
  have ex : 12*(m:ℝ)^2*s^3 ≤ 2^(4+b*2+r J i*3) := by
    rw [pow_add,pow_add,pow_mul,pow_mul]
    exact mul_le_mul (mul_le_mul (by norm_num : (12:ℝ) ≤ 2^4)
      (pow_le_pow_left₀ (by positivity) m2 2) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) s2 3) (by positivity) (by positivity)
  have ht : 24*(m:ℝ) ≤ 2^(5+b) := by
    rw [pow_add]
    exact mul_le_mul (by norm_num) m2 (by positivity) (by positivity)
  have h₁ := Params.scale_down (by norm_num : (9:ℝ) ≤ 2^4)
    (show 4+(4*z+2) ≤ eps J i by unfold eps z; omega)
  have h₂ := Params.scale_down m2 (show b+(4*z+2) ≤ k J i by unfold k b z; omega)
  have h₃ := Params.scale_down ex (show 4+b*2+r J i*3+(4*z+2) ≤ e J i-1 by
    rw [e,r]; change _ ≤ 12*z+5*J-1; omega)
  have h₄ := Params.scale_down ht (show 5+b+(4*z+2) ≤ e J (i+1) by
    rw [e,step]; change _ ≤ 12*(2*z)+5*J; omega)
  have total := Params.scale_down (by norm_num : (4:ℝ) ≤ 2^2)
    (show 2+2*t J i ≤ 4*z+2 by have l : t J i ≤ 2*z := t_upper h i; omega)
  calc
    (plan J i).error =
        9 / (2:ℝ)^eps J i + m / 2^k J i +
          12*m^2*s^3 / 2^(e J i-1) + 24*m / 2^e J (i+1) := by
      unfold Plan.error Slot.allowance Slot.tol
      dsimp only [s,plan,slot,m]
      ring
    _ ≤ 4 / (2:ℝ)^(4*z+2) := (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by ring)
    _ ≤ _ := total

theorem price (J i : ℕ) :
    (plan J i).price = 8*(width J)^2*r J i + 46*width J*e J (i+1) := by
  simp only [Plan.price,Slot.bits,plan,slot]
  ring

end Level
end Lemmata.PerfectComm.StabGen.Sharp
