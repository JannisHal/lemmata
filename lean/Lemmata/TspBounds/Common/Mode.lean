module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Lemmata.TspBounds

/-!
For each weight k use success probability (k+1)/(n+2). The requested
weight is a mode and both entries are strictly positive, including at the
endpoints. All subsequent estimates can therefore be used with unscaled
positive vectors and no continuity argument.
-/

noncomputable section
namespace TspCount
open Finset

def bin (n : ℕ) (x y : ℝ) (i : ℕ) := x^i * y^(n-i) * (n.choose i : ℝ)

lemma consecutive {n i : ℕ} (h : i < n) (x y : ℝ) :
    ((i:ℝ)+1)*y*bin n x y (i+1) = ((n:ℝ)-i)*x*bin n x y i := by
  have hc : (n.choose (i+1):ℝ)*(i+1) = (n.choose i:ℝ)*(n-i) := by
    rw [← Nat.cast_sub h.le]
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold bin
  rw [pow_succ, show n-i=n-(i+1)+1 by omega, pow_succ y]
  linear_combination x*x^i*y*y^(n-(i+1)) * hc

lemma heaviest {n k : ℕ} (hk : k ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : x+y=1) (hm : ((n:ℝ)+2)*x=k+1) (i : ℕ) (hi : i ≤ n) :
    bin n x y i ≤ bin n x y k := by
  have step (j : ℕ) (hj : j < n) :
      ((j:ℝ)+1)*y*(bin n x y (j+1)-bin n x y j) =
        ((k:ℝ)-j-x)*bin n x y j := by
    rw [mul_sub,consecutive hj]
    have h : ((n:ℝ)-j)*x - (j+1)*y = k-j-x := by
      linear_combination hm - ((j:ℝ)+1)*hu
    rw [← sub_mul,h]
  have up (j : ℕ) (hj : j < k) : bin n x y j ≤ bin n x y (j+1) := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < ((j:ℝ)+1)*y)
    rw [step j (hj.trans_le hk)]
    exact mul_nonneg (by linarith [show (j:ℝ)+1 ≤ k by exact_mod_cast hj])
      (by unfold bin; positivity)
  have dn (j : ℕ) (hj : k ≤ j) (hn : j < n) : bin n x y (j+1) ≤ bin n x y j := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < ((j:ℝ)+1)*y)
    rw [step j hn]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [show (k:ℝ) ≤ j by exact_mod_cast hj])
      (by unfold bin; positivity)
  rcases le_total i k with h|h
  · have aux (a : ℕ) (ha : i ≤ a) (hb : a ≤ k) : bin n x y i ≤ bin n x y a := by
      induction a, ha using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (up j hb)
    exact aux k h le_rfl
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (dn j hj hi).trans (ih (by omega))

def prob (n k : ℕ) : ℝ := ((k:ℝ)+1)/(n+2)

lemma mode {n k : ℕ} (hk : k ≤ n) :
    1 ≤ ((n:ℝ)+1)*bin n (prob n k) (1-prob n k) k := by
  let x := prob n k
  have hx : 0 < x := by unfold x prob; positivity
  have hy : 0 < 1-x := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr
    linarith [show (k:ℝ) ≤ n by exact_mod_cast hk]
  have hu : x+(1-x)=1 := by ring
  have hm : ((n:ℝ)+2)*x=k+1 := mul_div_cancel₀ _ (by positivity)
  calc
    (1:ℝ) = (x+(1-x))^n := by rw [hu,one_pow]
    _ = ∑ i ∈ range (n+1), bin n x (1-x) i := add_pow _ _ _
    _ ≤ ∑ _i ∈ range (n+1), bin n x (1-x) k := by
      exact sum_le_sum fun i hi => heaviest hk hx hy hu hm i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by simp [x]

def vec (n k : ℕ) (b : Bool) : ℝ :=
  if b then Real.sqrt (prob n k) else Real.sqrt (1-prob n k)

structure UnitPair (f : Bool → ℝ) : Prop where
  pos : ∀ b, 0 < f b
  normal : f false ^ 2 + f true ^ 2 = 1

theorem unit {n k : ℕ} (hk : k ≤ n) : UnitPair (vec n k) := by
  have hx : 0 < prob n k := by unfold prob; positivity
  have hy : 0 < 1-prob n k := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr
    linarith [show (k:ℝ) ≤ n by exact_mod_cast hk]
  constructor
  · intro b; cases b <;> simp [vec,Real.sqrt_pos.mpr hx,Real.sqrt_pos.mpr hy]
  · simp [vec, Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

end TspCount
