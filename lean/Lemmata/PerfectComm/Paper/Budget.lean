module

public import Lemmata.PerfectComm.Paper.Level
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Separate counts for pure-pair messages and steps which consume list slots. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper

def listSize (u : ℕ) := 1024*u
def width (u : ℕ) := Nat.clog 2 (listSize u)
def sparsity (t b : ℕ) := 8*t+9*b+40
def initialCost (u : ℕ) := 2^21*u + listSize u * (63*u + 63*width u + 518)

namespace Base
variable {R W W' : ℝ} {n k : ℕ}

def slow : ℝ := 1 - 1 / 2^21
def fast : ℝ := 1 - 3065 / (4096 * 1024)

lemma slow_pos : 0 ≤ slow := by norm_num [slow]
lemma fast_pos : 0 ≤ fast := by norm_num [fast]
lemma fast_slow : fast ≤ slow := by norm_num [fast,slow]

structure Budget (R W : ℝ) (n k : ℕ) : Prop where
  steps : W * slow^n ≤ R
  slots : W * fast^k ≤ R

lemma Budget.pair (h : Budget R W (n+1) k) (p : 0 ≤ W) (gain : W' ≤ W * slow) :
    Budget R W' n k := by
  have sm := gain.trans (mul_le_of_le_one_right p (show slow ≤ 1 by norm_num [slow]))
  refine ⟨?_,(mul_le_mul_of_nonneg_right sm (pow_nonneg fast_pos k)).trans h.slots⟩
  apply (mul_le_mul_of_nonneg_right gain (pow_nonneg slow_pos n)).trans
  rw [mul_assoc,← pow_succ']
  exact h.steps

lemma Budget.index (h : Budget R W (n+1) (k+1)) (p : 0 ≤ W) (gain : W' ≤ W * fast) :
    Budget R W' n k := by
  refine ⟨(h.pair p (gain.trans (mul_le_mul_of_nonneg_left fast_slow p))).steps,?_⟩
  apply (mul_le_mul_of_nonneg_right gain (pow_nonneg fast_pos k)).trans
  rw [mul_assoc,← pow_succ']
  exact h.slots

lemma sparse_decrease : fast^1024 ≤ 1/2 := by
  have le : fast ≤ Real.exp (-(3065 / (4096 * 1024))) := by
    unfold fast
    linarith [Real.add_one_le_exp (-(3065 / (4096 * 1024)))]
  apply (pow_le_pow_left₀ fast_pos le 1024).trans
  rw [← Real.exp_nat_mul,one_div,← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_neg,
    Real.exp_le_exp]
  linarith [Real.log_two_lt_d9]

lemma Budget.start (p : 0 ≤ W) (u : ℕ) :
    Budget (W / 2^u) W (2^21*u) (listSize u) := by
  have a : slow^(2^21*u) ≤ 1/(2:ℝ)^u := by
    unfold slow
    apply StabGen.shrink_pow (by norm_num)
    push_cast
    linarith
  have b : fast^(listSize u) ≤ 1/(2:ℝ)^u := by
    rw [listSize,pow_mul,← one_div_pow]
    exact pow_le_pow_left₀ (pow_nonneg fast_pos _) sparse_decrease _
  rw [div_eq_mul_one_div W]
  exact ⟨mul_le_mul_of_nonneg_left a p,mul_le_mul_of_nonneg_left b p⟩

lemma initial_bits (u : ℕ) :
    2^21*u + listSize u * H (sparsity u (width u) + (u+20)) 20 = initialCost u := by
  unfold H initialCost sparsity
  rw [show Nat.clog 2 (20+1) = 5 by decide]
  ring

end Base
end Lemmata.PerfectComm.Paper
