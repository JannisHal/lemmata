module

public import Lemmata.TspBounds.Hamilton.Contraction
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Lemmata.TspBounds

noncomputable section
namespace Hamilton.Row
open Finset

def mix (x y : Bits) : ℝ := (∑ a : Bits, t ^ price (plugs a x y)) / 8

lemma mix_nonneg (x y : Bits) : 0 ≤ mix x y := by
  have := t_pos
  unfold mix
  positivity

def val (f : Bool → ℝ) (x : Bits) : ℝ := f x.1 * f x.2.1 * f x.2.2

def unswap (a : Bool) (x : Pair) : Pair := swap a x.1 x.2

def readIn (a : Bits) (m : Mask) : Bits :=
  ((unswap a.1 m.1).1, (unswap a.2.1 m.2.1).1, (unswap a.2.2 m.2.2).1)
def readOut (a : Bits) (m : Mask) : Bits :=
  ((unswap a.1 m.1).2, (unswap a.2.1 m.2.1).2, (unswap a.2.2 m.2.2).2)

def wiring (a : Bits) : (Bits × Bits) ≃ Mask where
  toFun z := plugs a z.1 z.2
  invFun m := (readIn a m,readOut a m)
  left_inv := by
    intro z
    rcases a with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl
  right_inv := by
    intro z
    rcases a with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl

lemma average_one (f g : Bool → ℝ) (m : Pair) :
    (∑ a, f (unswap a m).1 * g (unswap a m).2) =
    2 * term (f false*g false) ((f false*g true+f true*g false)/2) (f true*g true) m := by
  rcases m with ⟨x,y⟩
  cases x <;> cases y <;> simp [unswap,swap,term] <;> ring

lemma average_three (f g : Bool → ℝ) (m : Mask) :
    (∑ a, val f (readIn a m) * val g (readOut a m)) =
    8 * mass (f false*g false) ((f false*g true+f true*g false)/2) (f true*g true) m := by
  let h (z : Pair) (r : Bool) := f (unswap r z).1 * g (unswap r z).2
  calc
    _ = (∑ a, h m.1 a)*(∑ b, h m.2.1 b)*(∑ c, h m.2.2 c) := by
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,val,readIn,readOut,h]
      ring
    _ = _ := by unfold h mass; rw [average_one,average_one,average_one]; ring

theorem avg (f g : Bool → ℝ) :
    (∑ x, ∑ y, mix x y * (val f x * val g y)) =
    ∑ m, t ^ price m * mass (f false*g false)
      ((f false*g true+f true*g false)/2) (f true*g true) m := by
  unfold mix
  simp only [div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [← Fintype.sum_prod_type',sum_comm]
  have hv (a : Bits) :
      (∑ z : Bits × Bits, t ^ price (plugs a z.1 z.2) * (val f z.1 * val g z.2)) =
      ∑ m, t ^ price m * (val f (readIn a m) * val g (readOut a m)) := by
    refine Fintype.sum_equiv (wiring a) _ _ ?_
    intro z
    change _ = t ^ price (plugs a z.1 z.2) *
      (val f ((wiring a).symm (wiring a z)).1 * val g ((wiring a).symm (wiring a z)).2)
    rw [Equiv.symm_apply_apply]
  simp_rw [hv]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro m _
  rw [← mul_sum,average_three]
  ring

def Normal (f : Bool → ℝ) : Prop :=
  (∀ a, 0 ≤ f a) ∧ f false ^ 2 + f true ^ 2 = 1

theorem contraction (f g : Bool → ℝ) (hf : Normal f) (hg : Normal g) :
    (∑ x, ∑ y, mix x y * (val f x * val g y)) ≤ lam := by
  rw [avg,histogram]
  obtain ⟨hf,hu⟩ := hf
  obtain ⟨hg,hv⟩ := hg
  have h := scalar (hf false) (hf true) (hg false) (hg true) hu hv
  let p := f false * g false
  let r := f true * g true
  let q := (f false * g true + f true * g false)/2
  have hp : 0 ≤ p := mul_nonneg (hf _) (hg _)
  have hr : 0 ≤ r := mul_nonneg (hf _) (hg _)
  have hq : 0 ≤ q := by unfold q; exact div_nonneg (add_nonneg
    (mul_nonneg (hf _) (hg _)) (mul_nonneg (hf _) (hg _))) (by norm_num)
  have ha : p+r ≤ 1 := by
    unfold p r
    nlinarith [sq_nonneg (f false - g false), sq_nonneg (f true - g true)]
  have hb : q ≤ 1 := by
    unfold q
    nlinarith [sq_nonneg (f false - g true), sq_nonneg (f true - g false)]
  have hc : 6*q*(p+r)^2 + 8*q^3 ≤ 6*(1:ℝ)*1^2 + 8*1^3 := by gcongr
  refine (add_le_add h (mul_le_mul_of_nonneg_left hc (pow_nonneg t_pos.le 40))).trans ?_
  norm_num [t,lam]

end Hamilton.Row
