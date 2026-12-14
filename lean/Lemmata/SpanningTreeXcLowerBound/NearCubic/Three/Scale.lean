module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Ceiling

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A is the fiftieth root of log n. This choice keeps all powers
integral in the eventual estimates. The large threshold is used to
isolate the absolute constants, including a fixed geometric ratio. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

open Filter
variable {n s k t r : ℕ} {L a : ℝ}
set_option exponentiation.threshold 6000

def rootScale (L : ℝ) := exp (log L / 50)
def countArms (a : ℝ) := ⌈a^54⌉₊
def armLength (a : ℝ) := ⌈log a / 4⌉₊ + 2
def ratio : ℝ := 10^150
def precise (a : ℝ) := a^24
def chunk (n : ℕ) (a : ℝ) := ⌊(n:ℝ)/a^57⌋₊
def levelFee (n : ℕ) (L : ℝ) := 10^390*L/(n:ℝ)^2
def maximumLoad (n : ℕ) (L : ℝ) := (n:ℝ)^2/(10^400*L)
def goal (n : ℕ) (L : ℝ) := (n:ℝ)^3/(10^430*L^3)
def lengths (L : ℝ) (b : Bool) := if b then Q L else repairs L
def trigger (n : ℕ) (L : ℝ) (b : Bool) := if b then 1/L^100 else rare n
def risk (n : ℕ) (a : ℝ) (b : Bool) := if b then a^60/n else a^110/n
def signal (n : ℕ) (L : ℝ) (b : Bool) := if b then 1/L^80 else tiny n
def minority (L : ℝ) := 1/L^40

structure Regime (n s k t : ℕ) (L a : ℝ) : Prop where
  old : FiveLog.Large n s (branches n) L
  ap : 0 < a
  power : a^50 = L
  deep : 10^4 ≤ log a
  number : k = countArms a
  length : t = armLength a

theorem regime_at_log (hn : 0 < n) (hl : 500000 ≤ log (log n)) :
    Regime n (layerSize n) (countArms (rootScale (log n))) (armLength (rootScale (log n)))
      (log n) (rootScale (log n)) := by
  have h := large_at_log hn (by linarith)
  refine ⟨h,exp_pos _,?_,?_,rfl,rfl⟩
  · rw [rootScale,← exp_nat_mul,show (↑(50:ℕ):ℝ)*(log (log n)/50) =
      log (log n) by push_cast; ring,exp_log h.Lp]
  rw [rootScale,log_exp]
  linarith

theorem eventually_deep : ∀ᶠ n : ℕ in atTop, 500000 ≤ log (log n) := by
  have ht : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact ht.eventually (eventually_ge_atTop _)

namespace Regime
variable (c : Regime n s k t L a)
include c

lemma big : 10^1000 ≤ a := by
  have h := c.deep
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine le_trans ?_ (exp_log c.ap).le
  refine le_trans ?_ (exp_le_exp.mpr h)
  rw [show (10:ℝ)^4 = ↑(10000:ℕ)*1 by norm_num,exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h₂ 10000)
  rw [show (10000:ℕ) = 10*1000 by decide,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma a1 : 1 ≤ a := le_trans (by norm_num) c.big
lemma num {x : ℝ} (hx : x ≤ 10^1000) : x ≤ a := hx.trans c.big

lemma bump {x : ℝ} (hx : x ≤ 10^1000) {i j : ℕ} (h : i < j) :
    x * a^i ≤ a^j := by
  have hp := c.ap
  refine le_trans (mul_le_mul_of_nonneg_right (c.num hx) (by positivity)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ c.a1 h

lemma dom : a^5000 ≤ n := by
  have hL : 10^4 ≤ L/2 := by
    linarith [c.old.Lp,c.num (x := 20000) (by norm_num),
      (le_self_pow₀ c.a1 (by decide : (50:ℕ) ≠ 0)).trans c.power.le]
  have hh := dominates hL
  have hl : L^50 ≤ exp (L/2) := by
    refine le_trans ?_ hh
    rw [div_pow]
    have := pow_pos c.old.Lp 50
    linarith
  refine le_trans ?_ c.old.expL.le
  rw [show (5000:ℕ) = 50*100 by decide,pow_mul,c.power,show (100:ℕ) = 50+50 by decide,pow_add]
  refine le_trans (mul_self_le_mul_self (by have := c.old.Lp; positivity) hl) ?_
  rw [← exp_add,add_halves]

lemma ample {x : ℝ} (hx : x ≤ 10^1000) {i : ℕ} (h : i < 5000) :
    x * a^i ≤ n := (c.bump hx h).trans c.dom

lemma below_n {i : ℕ} (h : i ≤ 5000) : a^i ≤ n := (pow_le_pow_right₀ c.a1 h).trans c.dom

lemma klo : a^54 ≤ (k:ℝ) := by rw [c.number]; exact Nat.le_ceil _
lemma kp : (0:ℝ) < k := by have := c.ap; exact lt_of_lt_of_le (by positivity) c.klo
lemma kpos : 0 < k := by exact_mod_cast c.kp
lemma khi : (k:ℝ) ≤ 2*a^54 := by
  rw [c.number,countArms]
  have := c.ap
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ a^54),one_le_pow₀ (n := 54) c.a1]

lemma tlo : log a / 4 + 2 ≤ (t:ℝ) := by
  rw [c.length,armLength]
  push_cast
  exact add_le_add (Nat.le_ceil _) le_rfl

lemma thi : (t:ℝ) ≤ log a / 4 + 3 := by
  have hh : 0 ≤ log a / 4 := by linarith [c.deep]
  rw [c.length,armLength]
  push_cast
  linarith [Nat.ceil_lt_add_one hh]

lemma tsmall : (t:ℝ)+3 ≤ a/2 := by
  linarith [log_le_sub_one_of_pos c.ap,c.thi,c.num (x := 100) (by norm_num)]

lemma width_lo : a^54 ≤ (arity k t:ℝ) := by
  rw [arity]
  push_cast
  exact c.klo.trans (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) t]))

lemma width_hi : (arity k t:ℝ) ≤ a^55 := by
  rw [arity]
  push_cast
  have := c.ap
  refine (mul_le_mul c.tsmall c.khi (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Regime
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
