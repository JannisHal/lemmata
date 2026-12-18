module

public import Lemmata.PerfectComm.Paper.Budget

@[expose] public section

/-! The depth and initial progress from the parameter table. All inequalities
are over natural numbers. Multiplication by 2·2ᵈ eliminates the two fractions
in the ceiling defining u. -/
namespace Lemmata.PerfectComm.Paper.Schedule
open Lemmata.PerfectComm (digits)
variable {L J d u i : ℕ}

def depth (L J : ℕ) := Nat.log 2 (4*L/J)
def start (L d : ℕ) := (2*L+(d+2)*2^d + (2*2^d-1)) / (2*2^d)

structure Profile (L J d u : ℕ) : Prop where
  large : 28 ≤ J
  scale : J*2^d ≤ 4*L
  short : 2*L < J*2^d
  lower : 2*L+(d+2)*2^d ≤ 2*u*2^d
  upper : 2*u*2^d ≤ 2*L+(d+4)*2^d
  dlo : J ≤ 2*d
  dhi : d+3 ≤ J
  room : 256*J ≤ 2^d

lemma digits_bound (n : ℕ) : n < 2^digits n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
lemma digits_ge_one (n : ℕ) : 1 ≤ digits n := Nat.succ_pos _

lemma half_power (h : 28 ≤ J) : 256*J ≤ 2^(J/2) := by
  have aux (q : ℕ) (hq : 14 ≤ q) : 512*(q+1) ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => decide
    | succ q _ ih => rw [pow_succ]; omega
  have := aux (J/2) (by omega)
  omega

lemma many_names (h : 28 ≤ J) : 3072*J ≤ 2^J := by
  induction J,h using Nat.le_induction with
  | base => decide
  | succ J _ ih => rw [pow_succ]; omega

theorem profile (pl : 1 ≤ L) (big : 28 ≤ digits L) :
    Profile L (digits L) (depth L (digits L)) (start L (depth L (digits L))) := by
  let J := digits L
  let d := depth L J
  have pos : 0 < J := digits_ge_one L
  have lo : 2^J ≤ 2*L := (pow_succ' 2 (Nat.log 2 L)).le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega : L ≠ 0)))
  have hi : L < 2^J := digits_bound L
  have scale : J*2^d ≤ 4*L := by
    rw [mul_comm,← Nat.le_div_iff_mul_le pos]
    apply Nat.pow_log_le_self
    have le : 1 ≤ 4*L/J := by
      rw [Nat.le_div_iff_mul_le pos,one_mul]
      have := Nat.lt_two_pow_self (n:=J)
      omega
    omega
  have short : 2*L < J*2^d := by
    have next : 4*L < 2^(d+1)*J := (Nat.div_lt_iff_lt_mul pos).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    rw [pow_succ] at next
    linarith
  have dhi : d+3 ≤ J := by
    by_contra! h
    have sm : 2^J ≤ 2^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at sm
    have more := Nat.mul_le_mul_right (2^d) (show 28 ≤ J from big)
    linarith
  have half := half_power (J:=J) big
  have floor : J-J/2 ≤ d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ 2^(J/2) * 2^(J-J/2) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^J := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ J*2^d := lo.trans short.le
  have room : 256*J ≤ 2^d := half.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let x := 2*L+(d+2)*2^d
  let y := 2*2^d
  have py : 0 < y := by unfold y; positivity
  have ceiling : x ≤ start L d * y := by
    have high := Nat.lt_mul_div_succ (x+(y-1)) py
    rw [mul_add,mul_one,mul_comm y (_ / _)] at high
    change x ≤ (x+(y-1))/y * y
    omega
  have above : start L d * y ≤ x + (y-1) := Nat.div_mul_le_self ..
  have low : 2*L+(d+2)*2^d ≤ 2*start L d*2^d := by
    rw [mul_comm 2 (start L d),mul_assoc]
    exact ceiling
  have up : 2*start L d*2^d ≤ 2*L+(d+4)*2^d := by
    have le := above.trans (Nat.add_le_add_left (Nat.sub_le y 1) x)
    unfold x y at le
    linarith only [le]
  exact ⟨big,scale,short,low,up,by change J ≤ 2*d; omega,dhi,room⟩

namespace Profile
variable (h : Profile L J d u)
include h

lemma u_low : J ≤ 2*u := by
  have min := Nat.mul_le_mul_right (2^d) h.dlo
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^d)
  linarith only [min,h.scale,h.lower,Nat.zero_le (2^d)]

lemma u_high : u ≤ J := by
  have mx := Nat.mul_le_mul_right (2^d) h.dhi
  have lt : 2*u*2^d < (2*J+1)*2^d := by linarith only [mx,h.upper,h.short]
  have := Nat.lt_of_mul_lt_mul_right lt
  omega

lemma u_precise : 25*u*2^d ≤ 25*L+13*(J*2^d) := by
  have mx := Nat.mul_le_mul_right (2^d) h.dhi
  have min := Nat.mul_le_mul_right (2^d) h.large
  linarith only [mx,min,h.upper,Nat.zero_le (2^d)]

lemma u_room : d+16 ≤ 2*u := by
  have min := Nat.mul_le_mul_right (2^d) h.large
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^d)
  linarith only [min,h.scale,h.lower,Nat.zero_le (2^d)]

lemma u_pos : 14 ≤ u := by have := h.u_low; have := h.large; omega

lemma b_high : width u ≤ J := by
  rw [width,Nat.clog_le_iff_le_pow (by decide : 1 < 2),listSize]
  have := h.u_high
  have := many_names h.large
  omega

lemma b_low : 10 ≤ width u := by
  have := h.u_pos
  have size := Nat.le_pow_clog (by decide : 1 < 2) (listSize u)
  unfold listSize at size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^10 ≤ 2^width u from le_trans (by omega : 2^10 ≤ 1024*u) size)

end Profile
end Lemmata.PerfectComm.Paper.Schedule
