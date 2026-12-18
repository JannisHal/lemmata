module

public import Lemmata.PerfectComm.Deterministic.Base
public import Lemmata.PerfectComm.Multi.Bound

@[expose] public section

/-! Full public recursion and communication accounting. We charge
32 m³ (2^i - 1) separately, because the cost independent of the level
is summed geometrically, not once per level at the top scale. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Build
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect)
open Base (Deep Wide)

variable {α : Type} [Fintype α] [Labels α] [Nonempty α]
  {G : SimpleGraph α} {m J d i r H : ℕ}

def make (G : SimpleGraph α) (d m : ℕ) : ℕ → Routine α
  | 0 => Base.run G d m m
  | i+1 => increase G m (4*2^i) (m*2^i) (make G d m i)

def cost (m i : ℕ) := (5980+11808*i)*m^2*2^i + 32*m^3*(2^i-1)

theorem cost_step (m i : ℕ) :
    cost m i + cost m i + (Params.plan m (4*2^i) (m*2^i)).price = cost m (i+1) := by
  have pos : 0 < (2:ℕ)^i := by positivity
  have eq : 2^(i+1)-1 = (2^i-1)+(2^i-1)+1 := by rw [pow_succ]; omega
  rw [Params.price]
  unfold cost
  rw [eq,pow_succ]
  ring

theorem cost_bound (m i : ℕ) (small : i ≤ m) (pos : 0 < m) :
    cost m i ≤ 18000*m^3*2^i := by
  have high : 5980+11808*i ≤ 17968*m := by omega
  unfold cost
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ high))
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans_eq (by ring)

theorem run (pg : Perfect G) (depth : Deep d) (wide : Wide d H)
    (pj : 0 < J) (mul : m = H*J)
    (ord : Fintype.card α < 2^(2^(2*m))) (limit : i+r = J) :
    Implements G m (4*2^i) ((12*J+12*r)*2^i) (256*(m*2^i)) (cost m i) (make G d m i) := by
  have width : 16*J ≤ m := (Nat.mul_le_mul_right J wide.1).trans_eq mul.symm
  have pm : 16 ≤ m := by omega
  induction i generalizing r with
  | zero =>
    have eq : r = J := by omega
    rw [eq,show 12*J+12*J = 24*J by omega]
    simp only [make,cost,pow_zero,mul_one,mul_zero,add_zero,Nat.sub_self]
    exact Base.initial pg depth wide pj mul
  | succ i ih =>
    have prev := ih (r:=r+1) (by omega)
    have pos : 0 < (2:ℕ)^i := by positivity
    have param : Params.Bounds (Fintype.card α) m (4*2^i) (m*2^i) :=
      ⟨pm,ord,Nat.le_mul_of_pos_right _ pos,Nat.mul_le_mul_right _ (by omega),
        Params.index pm (by omega)⟩
    have size : (4*2^i)*m ≤ 4*(m*2^i) := le_of_eq (by ring)
    have t : (12*J+12*(r+1))*2^i ≤ 3*(m*2^i) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have pay : (12*J+12*r)*2^(i+1)+2*(4*2^i)+3 ≤ 2*((12*J+12*(r+1))*2^i) := by
      rw [pow_succ]
      linarith only [pos]
    have step := increase_ok pg param size t pay prev
    rw [cost_step] at step
    rw [make,show 4*2^(i+1)=2*(4*2^i) by ring,show 256*(m*2^(i+1))=512*(m*2^i) by ring]
    exact step

end Lemmata.PerfectComm.StabGen.Build
