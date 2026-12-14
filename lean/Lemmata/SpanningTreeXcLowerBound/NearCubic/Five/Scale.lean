module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Finite

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Parameters on the original layer. Q is of order log log n.
The very large displayed threshold simplifies checking all constants. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open Filter
variable {n s k r : ℕ} {L : ℝ}
set_option exponentiation.threshold 2500

def Q (L : ℝ) := moments (log L)
def precision (L : ℝ) := (Q L:ℝ)^14
def floorHigh (L : ℝ) := 1 / L^10
def linkFee (n : ℕ) (L : ℝ) := 10^80 * L^3 / (n:ℝ)^2
def loadMax (n : ℕ) (L : ℝ) := (n:ℝ)^2 / (10^85 * L^3)
def goal (n : ℕ) (L : ℝ) := (n:ℝ)^3 / (10^110 * L^5)

structure Large (n s k : ℕ) (L : ℝ) : Prop extends Scale n s k L where
  logBig : 10^4 ≤ log L

lemma large_at_log (hn : 0 < n) (hl : 10^4 ≤ log (log n)) :
    Large n (layerSize n) (branches n) (log n) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := log_nonneg hp
  have h1 : 0 < log n := by
    by_contra! h
    rw [le_antisymm h hh,log_zero] at hl
    norm_num at hl
  exact ⟨at_log hn (by linarith [log_le_sub_one_of_pos h1]),hl⟩

lemma eventually_large : ∀ᶠ n : ℕ in atTop, Large n (layerSize n) (branches n) (log n) := by
  have ht : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop (10^4))]
    with n hn hl
  exact large_at_log hn hl

namespace Large
variable (c : Large n s k L)
include c

lemma sp : 0 < (s:ℝ) := by exact_mod_cast c.spos
lemma slow : (n:ℝ) ≤ 16*s := by exact_mod_cast c.slo
omit c in
lemma Qlo : 1000 * log L ≤ Q L := Nat.le_ceil _
lemma Qpos : 0 < Q L := Nat.ceil_pos.mpr (by linarith [c.logBig])
lemma Q1 : 1 ≤ (Q L:ℝ) := by exact_mod_cast c.Qpos
lemma Qp : 0 < (Q L:ℝ) := by exact_mod_cast c.Qpos

lemma Qle : (Q L:ℝ) ≤ 1001 * log L := by
  have hp : 0 ≤ 1000 * log L := by linarith [c.logBig]
  unfold Q moments
  linarith [Nat.ceil_lt_add_one hp,c.logBig]

lemma Qsmall : (Q L:ℝ)^50 ≤ L := by
  have hp : 0 < log L := by linarith [c.logBig]
  have hh := dominates c.logBig
  rw [exp_log c.Lp] at hh
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) c.Qle 50).trans (le_trans ?_ hh)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma Qpow {d : ℕ} (hd : d ≤ 50) : (Q L:ℝ)^d ≤ L :=
  (pow_le_pow_right₀ c.Q1 hd).trans c.Qsmall

lemma Qu : (Q L:ℝ) ≤ L := by simpa using c.Qpow (by decide : 1 ≤ 50)

lemma lowerU : 1 ≤ precision L := one_le_pow₀ c.Q1
lemma upperU : precision L ≤ fine k := by
  have hh : precision L ≤ L := c.Qpow (by decide)
  unfold fine
  linarith [c.klo,c.Lp]

lemma t_le : tolerance n ≤ floorHigh L := by
  have h : L ≤ (n:ℝ) := by linarith [c.expL,add_one_le_exp L]
  exact one_div_le_one_div_of_le (pow_pos c.Lp _)
    ((pow_le_pow_left₀ c.Lp.le h 10).trans (pow_le_pow_right₀ c.n1 (by decide)))

lemma Qbig : L^1000 ≤ (4:ℝ)^(Q L) := by
  calc
    _ = exp (↑(1000:ℕ)*log L) := by rw [exp_nat_mul,exp_log c.Lp]
    _ ≤ exp (↑(Q L)*1) := by rw [exp_le_exp,mul_one]; simpa using Qlo (L := L)
    _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le BranchingScale.exp_one_four _

lemma floor_ok : Floors (Q L) (k+1) (floorHigh L) := by
  have hp := c.Lp
  refine ⟨by unfold floorHigh; positivity,c.Qpos,?_,?_⟩
  · rw [div_pow,one_pow,mul_one_div,floorHigh]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) c.Qbig).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hk : ((k+1:ℕ):ℝ) ≤ L^2 := by push_cast; nlinarith [c.khi,c.big]
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ c.L1 (by decide)
  · have h1 : (1+floorHigh L)/floorHigh L ≤ L^11 := by
      unfold floorHigh
      field_simp
      linarith [mul_le_mul_of_nonneg_left c.big (pow_nonneg hp.le 10),
        one_le_pow₀ (n := 10) c.L1]
    have h2 : 0 < floorHigh L := by unfold floorHigh; positivity
    refine (log_le_log (by positivity) h1).trans ?_
    rw [log_pow]
    push_cast
    linarith [Qlo (L := L),c.logBig]

lemma tall : (n:ℝ)^2 ≤ 2^k := by
  have ht : 2*moments (L/100) ≤ k := by
    have hh : (2:ℝ)*moments (L/100) ≤ k := by
      unfold moments
      have hp := c.Lp
      linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1000*(L/100)),c.klo,c.L1]
    exact_mod_cast hh
  have hq := c.four_lower 2 (moments (L/100)) (by
    push_cast
    unfold moments
    linarith [Nat.le_ceil (1000*(L/100)),c.Lp])
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul] at hq
  exact hq.trans (pow_le_pow_right₀ (by norm_num) ht)

lemma goal_le : goal n L ≤ (n:ℝ)^3 := by
  unfold goal
  exact div_le_self (by positivity) (by linarith [one_le_pow₀ (n := 5) c.L1])

end Large
end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
