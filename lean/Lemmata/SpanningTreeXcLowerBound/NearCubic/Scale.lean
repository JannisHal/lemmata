module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Finite
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Bin

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Concrete parameters for the linear layer. Large constants keep
the elementary estimates separate.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open Filter
variable {n s k r : ℕ} {L : ℝ}

def layerSize (n : ℕ) := n/8
def branches (n : ℕ) := ⌈100*log n⌉₊
def bulk (n : ℕ) (L : ℝ) := ⌊(n:ℝ)/(10^6*L)⌋₊
def repairs (L : ℝ) := ⌈10000*L⌉₊
def moments (L : ℝ) := ⌈1000*L⌉₊
def loadLimit (n : ℕ) (L : ℝ) := (n:ℝ)^2/(10^60*L^4)
def rare (n : ℕ) := 1/(n:ℝ)^2000
def tiny (n : ℕ) := 1/(n:ℝ)^1000
def tolerance (n : ℕ) := 1/(n:ℝ)^500
def riskLimit (n : ℕ) (L : ℝ) := 10^14*L^2/n
def target (n : ℕ) (L : ℝ) := (n:ℝ)^3/(10^90*L^7)

structure Scale (n s k : ℕ) (L : ℝ) : Prop where
  expL : exp L = n
  big : 10^4 ≤ L
  klo : 100*L ≤ k
  khi : (k:ℝ) ≤ 101*L
  slo : n ≤ 16*s
  shi : 8*s ≤ n

theorem at_log (hn : 0 < n) (hl : 10^4 ≤ log n) :
    Scale n (layerSize n) (branches n) (log n) := by
  have he := exp_log (by positivity : 0 < (n:ℝ))
  have hl' : 0 ≤ log n := by linarith
  have hm : 8 ≤ n := by
    have h : (8:ℝ) ≤ n := by linarith [add_one_le_exp (log n)]
    exact_mod_cast h
  refine ⟨he,hl,Nat.le_ceil _,?_,by unfold layerSize; omega,by unfold layerSize; omega⟩
  unfold branches
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 100*log n by positivity)]

theorem eventually_scale : ∀ᶠ n : ℕ in atTop, Scale n (layerSize n) (branches n) (log n) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (eventually_ge_atTop (10^4))]
    with n hn hl
  exact at_log hn hl

set_option exponentiation.threshold 2500

lemma dominates (h : 10^4 ≤ L) : (10:ℝ)^320 * L^50 ≤ exp L := by
  have hl : 0 < L := by linarith
  refine le_trans ?_ (pow_div_factorial_le_exp L hl.le 500)
  rw [le_div_iff₀ (by positivity)]
  have hh : ((500:ℕ).factorial : ℝ) ≤ (500:ℝ)^500 := by exact_mod_cast Nat.factorial_le_pow 500
  have hpow : (10:ℝ)^320 * 500^500 ≤ L^450 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h 450)
    norm_num
  calc
    _ ≤ (10:ℝ)^320 * L^50 * 500^500 := by gcongr
    _ = (10^320 * (500:ℝ)^500)*L^50 := by ring
    _ ≤ L^450*L^50 := by gcongr
    _ = L^500 := by rw [← pow_add]

namespace Scale
variable (c : Scale n s k L)
include c

lemma L1 : 1 ≤ L := by linarith [c.big]
lemma Lp : 0 < L := by linarith [c.big]
lemma np : (0:ℝ) < n := (exp_pos L).trans_eq c.expL
lemma nbig : (10:ℝ)^4 ≤ n := by linarith [c.big,c.expL,add_one_le_exp L]
lemma n1 : (1:ℝ) ≤ n := by linarith [c.nbig]
lemma kp : (0:ℝ) < k := by linarith [c.klo,c.big]
lemma kpos : 0 < k := by exact_mod_cast c.kp
lemma spos : 0 < s := by
  have hs := c.slo
  have hn : 0 < n := by exact_mod_cast c.np
  omega
lemma bp : (0:ℝ) < ((2*s:ℕ):ℝ) := by have := c.spos; positivity
lemma bmin : (n:ℝ) ≤ 8*((2*s:ℕ):ℝ) := by exact_mod_cast (by have := c.slo; omega : n ≤ 8*(2*s))
lemma bmax : ((2*s:ℕ):ℝ) ≤ n := by exact_mod_cast (by have := c.shi; omega : 2*s ≤ n)

lemma dom {x : ℝ} (hx : x ≤ 10^320) {d : ℕ} (hd : d ≤ 50) :
    x * L^d ≤ n := by
  have hp := c.Lp
  refine le_trans ?_ ((dominates c.big).trans c.expL.le)
  exact mul_le_mul hx (pow_le_pow_right₀ c.L1 hd) (by positivity) (by positivity)

lemma room : 1000000*(k:ℝ)^2 ≤ s := by
  have hp := c.Lp
  have hh : (n:ℝ) ≤ 16*s := by exact_mod_cast c.slo
  have h := c.dom (x := 10^12) (by norm_num) (by decide : 2 ≤ 50)
  linarith [pow_le_pow_left₀ c.kp.le c.khi 2]

lemma fits : 4*k ≤ s := by
  have hr : (4:ℝ)*k ≤ s := by
    have hk : (1:ℝ) ≤ k := by exact_mod_cast c.kpos
    nlinarith [c.room]
  exact_mod_cast hr

end Scale
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
