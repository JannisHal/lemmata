module

public import Lemmata.TspBounds.Hamilton.Row
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace Lemmata.TspBounds

/-! A rational certificate for the averaged row, including a finite tariff
for inconsistent masks. The small extra term lets the counting proof handle
unrestricted erasures without a union bound over erased sets. -/

noncomputable section
namespace Hamilton.Row
open Finset

def t : ℝ := 32/125
def lam : ℝ := 119079/200000
lemma t_pos : 0 < t := by norm_num [t]
lemma t_lt : t < 1 := by norm_num [t]
lemma lam_pos : 0 < lam := by norm_num [lam]

def poly (p q r : ℝ) :=
  t^4 * (p^3 + r^3) + (2*t^3 + t^4) * (p^2*r + p*r^2) +
  (2+2*t^2+4*t^3+4*t^4)*p*q^2 + (2+6*t^2+4*t^3)*r*q^2

lemma mono {p q r P R : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hu : p ≤ P) (hv : r ≤ R) : poly p q r ≤ poly P q R := by
  have ht := t_pos
  have hP := hp.trans hu
  have hR := hr.trans hv
  unfold poly
  gcongr

def D : ℝ := 4.725614592
def E : ℝ := 0.489928261632

lemma diagonal {p q r : ℝ} (hs : p + r = 1) (he : (p-r)^2+4*q^2 = 1) :
    2 * poly p q r = 2*t^4 + (1/4 - (r-1/2)^2) * (D + E*(r-1/2)) := by
  have h : p = 1-r := by linarith
  subst p
  have hq : q^2 = r*(1-r) := by linarith
  unfold poly
  rw [hq]
  unfold t D E
  ring

lemma peak (z : ℝ) (hl : -1/2 ≤ z) :
    2*t^4 + (1/4-z^2)*(D+E*z) ≤ 2*0.595394 := by
  rcases le_total z 0 with hz|hz
  · have h : 0 ≤ D + E*z := by unfold D E; linarith
    have hh := mul_le_mul_of_nonneg_right (show 1/4-z^2 ≤ (1/4:ℝ) by nlinarith) h
    unfold D E at hh ⊢
    unfold t
    linarith
  · have hh := sq_nonneg (8*D*z-E)
    have h3 := mul_nonneg hz (sq_nonneg z)
    unfold D E at *
    unfold t
    linarith

theorem scalar {A B C F : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hf : 0 ≤ F)
    (h₁ : A^2+B^2=1) (h₂ : C^2+F^2=1) :
    poly (A*C) ((A*F+B*C)/2) (B*F) ≤ 0.595394 := by
  let k := (1-A*C-B*F)/2
  have hk : 0 ≤ k := by unfold k; nlinarith [sq_nonneg (A-C),sq_nonneg (B-F)]
  apply (mono (q := (A*F+B*C)/2) (mul_nonneg ha hc) (mul_nonneg hb hf)
    (le_add_of_nonneg_right hk) (le_add_of_nonneg_right hk)).trans
  have he : (A*C+k-(B*F+k))^2 + 4*((A*F+B*C)/2)^2 = 1 := by
    calc
      _ = (A^2+B^2)*(C^2+F^2) := by ring
      _ = 1 := by rw [h₁,h₂,one_mul]
  have hs : A*C+k+(B*F+k)=1 := by unfold k; ring
  have h := (diagonal hs he).trans_le (peak (B*F+k-1/2) (by linarith [mul_nonneg hb hf]))
  linarith

def term (p q r : ℝ) : Pair → ℝ
  | (false,false) => p
  | (true,true) => r
  | _ => q

def mass (p q r : ℝ) (m : Mask) :=
  term p q r m.1 * term p q r m.2.1 * term p q r m.2.2

set_option maxHeartbeats 2000000 in
theorem histogram (p q r : ℝ) :
    (∑ m : Mask, t ^ price m * mass p q r m) =
    poly p q r + t^40 * (6*q*(p+r)^2 + 8*q^3) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,price,mass,term,poly]
  ring

set_option exponentiation.threshold 500000 in
theorem volume_nat :
    2 * (119079:ℕ)^50000 * 125^19027 < 32^19027 * 200000^50000 := by decide +kernel

theorem volume : 2*lam^50000 < t^19027 := by
  have h : 2 * (119079:ℝ)^50000 * 125^19027 < 32^19027 * 200000^50000 := by
    exact_mod_cast volume_nat
  unfold t lam
  rw [div_pow,div_pow,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact h

end Hamilton.Row
