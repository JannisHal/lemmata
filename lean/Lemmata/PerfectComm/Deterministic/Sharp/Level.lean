module

public import Lemmata.PerfectComm.Deterministic.Sharp.Initial

@[expose] public section

/-! Parameters shared by all merges. Here J is the binary length of L.
The main order range is J ≥ 28. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j d : ℕ} {a b : ℝ}

namespace Level
variable {J L : ℕ}

def width (J : ℕ) := 60*J
def bits (J : ℕ) := 6 + digits J
def block (J i : ℕ) := J*2^i
def t (J i : ℕ) := (2*J-i-3)*2^i+3
def e (J i : ℕ) := 12*block J i+5*J
def k (J i : ℕ) := 4*block J i+bits J+5
def r (J i : ℕ) := 2*2^i+J+i
def anchor (J i : ℕ) := 2*2^i+bits J+8
def eps (J i : ℕ) := 4*block J i+6
def draws (J i : ℕ) := 8*block J i+J+2*bits J+17
def slot (J i : ℕ) : Slot := ⟨width J,k J i*2^anchor J i,k J i,r J i,e J (i+1),1/2^anchor J i⟩
def plan (J i : ℕ) : Plan :=
  ⟨slot J i,2^draws J i,1/2^eps J i,1/2^(e J i-1),1/2^(2*2^i)⟩

theorem bit_bound (h : 28 ≤ J) : 2*bits J+5 ≤ J := by
  have aux (b : ℕ) (u : 5 ≤ b) : 2*b+19 ≤ 2^b := by
    induction b,u using Nat.le_induction with
    | base => decide
    | succ b _ ih => rw [pow_succ]; omega
  unfold bits digits
  by_cases le : Nat.log 2 J < 5
  · omega
  · have := (aux _ (le_of_not_gt le)).trans (Nat.pow_log_le_self 2 (show J ≠ 0 by omega))
    omega

theorem width_le (J : ℕ) : width J ≤ 2^bits J := by
  rw [bits,pow_add,width]
  linarith only [below J]

theorem width_real (J : ℕ) : (width J : ℝ) ≤ 2^bits J := by exact_mod_cast width_le J

theorem base (J : ℕ) : block J 0 = J := by simp [block]
theorem step (J i : ℕ) : block J (i+1) = 2*block J i := by unfold block; rw [pow_succ]; ring
theorem large (J i : ℕ) : J ≤ block J i := Nat.le_mul_of_pos_right _ (by positivity)
theorem scale (h : 28 ≤ J) (i : ℕ) : 28*2^i ≤ block J i := Nat.mul_le_mul_right _ h
theorem t_zero (h : 28 ≤ J) : t J 0 = 2*J := by simp [t]; omega

theorem progress (h : 28 ≤ J) (le : i+1 ≤ J) : t J (i+1)+2*2^i+3 = 2*t J i := by
  have eq : 2*J-i-3 = 2*J-(i+1)-3+1 := by omega
  unfold t
  rw [eq,pow_succ]
  ring

theorem t_upper (h : 28 ≤ J) (i : ℕ) : t J i ≤ 2*block J i := by
  have b := Nat.mul_le_mul_right (2^i) (show 2*J-i-3+3 ≤ 2*J by omega)
  rw [add_mul] at b
  have p := Nat.one_le_pow i 2 (by decide)
  rw [t,block,← Nat.mul_assoc]
  omega

theorem enough (le : i+3 ≤ J) : block J i ≤ t J i := by
  apply le_trans _ (Nat.le_add_right ..)
  exact Nat.mul_le_mul_right _ (by omega)

theorem power (h : 28 ≤ J) (i : ℕ) : 1 ≤ e J i := by unfold e; omega

theorem capacity (h : 28 ≤ J) (i : ℕ) : k J i*2^anchor J i + 1 ≤ 2^r J i := by
  have small := bit_bound h
  have low := large J i
  have le : k J i + 1 ≤ 8*block J i := by unfold k; omega
  have a : k J i+1 ≤ 2^(3+digits J+i) := by
    apply le.trans
    rw [pow_add,pow_add,block,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (below J).le)
  have bd := Nat.mul_le_mul_right (2^anchor J i) a
  rw [Nat.add_mul,one_mul,← pow_add] at bd
  have hh : 3 + digits J + i + anchor J i ≤ r J i := by
    unfold r anchor
    unfold bits at *
    omega
  have pos : 0 < (2:ℕ)^anchor J i := by positivity
  exact le_trans (by omega) (Nat.pow_le_pow_right (by decide) hh)

theorem validSlot (h : 28 ≤ J) (i : ℕ) : (slot J i).Valid := by
  refine ⟨by simp only [slot,width]; omega,by simp only [slot,r]; omega,
    power h _,capacity h _,by simp only [slot]; positivity,?_,?_⟩
  · exact (one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (by norm_num)
  · simp only [slot]
    push_cast
    exact le_of_eq (by field_simp)

end Level
end Lemmata.PerfectComm.StabGen.Sharp
