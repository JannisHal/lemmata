module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Rational height certificates. The semantic domain is ℝ, so the
functional proof can be reused. Every machine word is required to have
a finite certificate. An irrational input has no such certificate. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

def Bits (x : ℝ) (b : ℕ) :=
  ∃ p q : ℤ, q ≠ 0 ∧ p.natAbs ≤ 2^b ∧ q.natAbs ≤ 2^b ∧ x*q = p

namespace Bits
variable {x y : ℝ} {a b d n : ℕ}

theorem mono (h : Bits x a) (le : a ≤ b) : Bits x b := by
  obtain ⟨p,q,nq,hp,hq,e⟩ := h
  have up := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) le
  exact ⟨p,q,nq,hp.trans up,hq.trans up,e⟩

theorem nat (h : n ≤ 2^a) : Bits n a :=
  ⟨n,1,by decide,by simpa using h,by simpa using Nat.one_le_pow a 2 (by decide),by simp⟩

theorem nat_small (n : ℕ) : Bits n n := nat (Nat.lt_two_pow_self (n:=n)).le

theorem zero (n : ℕ) : Bits 0 n := by
  simpa only [Nat.cast_zero] using nat (a:=n) (Nat.zero_le _)

theorem one (n : ℕ) : Bits 1 n := by
  simpa only [Nat.cast_one] using nat (Nat.one_le_pow n 2 (by decide))

theorem neg (h : Bits x a) : Bits (-x) a := by
  obtain ⟨p,q,nq,hp,hq,e⟩ := h
  exact ⟨-p,q,nq,by simpa using hp,hq,by rw [neg_mul,e,Int.cast_neg]⟩

theorem inv (h : Bits x a) : Bits x⁻¹ a := by
  by_cases z : x = 0
  · rw [z,inv_zero]; exact zero _
  obtain ⟨p,q,nq,hp,hq,e⟩ := h
  have ne : (p:ℝ) ≠ 0 := e ▸ mul_ne_zero z (by exact_mod_cast nq)
  exact ⟨q,p,by exact_mod_cast ne,hq,hp,by rw [← e,inv_mul_cancel_left₀ z]⟩

theorem mul (hx : Bits x a) (hy : Bits y b) : Bits (x*y) (a+b) := by
  obtain ⟨p,q,nq,hp,hq,e⟩ := hx
  obtain ⟨r,s,ns,hr,hs,g⟩ := hy
  exact ⟨p*r,q*s,mul_ne_zero nq ns,by rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hp hr,
    by rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hq hs,by push_cast; rw [← e,← g]; ring⟩

theorem div (hx : Bits x a) (hy : Bits y b) : Bits (x/y) (a+b) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem add (hx : Bits x a) (hy : Bits y b) : Bits (x+y) (a+b+1) := by
  obtain ⟨p,q,nq,hp,hq,e⟩ := hx
  obtain ⟨r,s,ns,hr,hs,g⟩ := hy
  refine ⟨p*s+q*r,q*s,mul_ne_zero nq ns,?_,?_,?_⟩
  · apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,pow_succ,pow_add,Nat.mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hp hs) (Nat.mul_le_mul hq hr)
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul hq hs).trans ((pow_add 2 a b).symm.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  · push_cast
    rw [← e,← g]
    ring

theorem sub (hx : Bits x a) (hy : Bits y b) : Bits (x-y) (a+b+1) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem pow (h : Bits x a) (n : ℕ) : Bits (x^n) (a*n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem twoPow (n : ℕ) : Bits (2^n) n := by
  exact_mod_cast nat (a:=n) (le_refl ((2:ℕ)^n))

theorem damp (h : Bits x a) (n : ℕ) : Bits (x / 2^n) (a+n) := h.div (twoPow n)

theorem sum {ι : Type} {L : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ L, Bits (f i) b) :
    Bits (∑ i ∈ L, f i) (L.card*(b+1)) := by
  induction L using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i L hi ih =>
    rw [card_insert_of_notMem hi,sum_insert hi]
    have prev := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ((h i (mem_insert_self ..)).add prev).mono (by rw [Nat.add_mul]; omega)

theorem list_sum {L : List ℝ} (h : ∀ x ∈ L, Bits x b) : Bits L.sum (L.length*(b+1)) := by
  induction L with
  | nil => exact zero _
  | cons x L ih =>
    rw [List.sum_cons,List.length_cons]
    have prev := ih (fun y hy => h y (List.mem_cons.mpr (.inr hy)))
    exact ((h x (List.mem_cons_self ..)).add prev).mono (by rw [Nat.add_mul]; omega)

theorem abs_le (hx : Bits x a) : |x| ≤ 2^a := by
  obtain ⟨p,q,nq,hp,hq,e⟩ := hx
  have pbd : |(p:ℝ)| ≤ 2^a := by
    exact_mod_cast (show |p| ≤ (2:ℤ)^a by simpa using (Int.ofNat_le.mpr hp))
  have qbd : (1:ℝ) ≤ |(q:ℝ)| := by
    have h : (1:ℤ) ≤ |q| := by simpa using (Int.ofNat_le.mpr (Int.natAbs_pos.mpr nq))
    exact_mod_cast h
  apply (le_mul_of_one_le_right (abs_nonneg x) qbd).trans
  rwa [← abs_mul,e]

theorem nat_bound (h : Bits (n:ℝ) b) : n ≤ 2^b := by
  have := h.abs_le
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at this
  exact_mod_cast this

end Bits
end Lemmata.PerfectComm.StabGen.Time
