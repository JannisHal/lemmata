module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Finite
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Coarse explicit scalar bounds. The large constants are used only to certify
an eventual statement, with no claim of useful finite thresholds.
-/

namespace BranchingScale
open Real Filter BranchingLayer BranchingMean BranchingFinite
noncomputable section

structure Scale (n s k : ℕ) (L l : ℝ) : Prop where
  expL : exp L = n
  expl : exp l = L
  big : 10^60 ≤ l
  mid : l^4 ≤ L
  high : L^20 ≤ n
  klo : L ≤ k*l
  khi : k*l ≤ 2*L
  slo : (n:ℝ) ≤ ((2*s:ℕ):ℝ)*L*l^2
  shi : (s:ℝ)*L*l^2 ≤ n

def layerSize (n : ℕ) := ⌊(n:ℝ) / (log n * (log (log n))^2)⌋₊
def branches (n : ℕ) := ⌈log n / log (log n)⌉₊

lemma exp_of_large {x : ℝ} (hx : 10^60 ≤ x) {m : ℕ} (hm : m ≤ 20) : x^m ≤ exp x := by
  have hx1 : 1 ≤ x := by linarith
  have hh : ((21:ℕ).factorial:ℝ) ≤ x := by
    refine le_trans ?_ hx
    norm_num [Nat.factorial]
  refine (pow_le_pow_right₀ hx1 hm).trans ?_
  refine le_trans ?_ (pow_div_factorial_le_exp x (by linarith) 21)
  rw [le_div_iff₀ (by positivity),show 21 = 20+1 from rfl,pow_succ]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

lemma exp_one_four : exp 1 ≤ 4 := by
  have he : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num)
    (by norm_num : (1:ℝ)/2 < 1)).trans (by norm_num)
  rw [show (1:ℝ) = 1/2+1/2 from by norm_num,exp_add]
  exact (mul_le_mul he he (exp_pos _).le (by norm_num)).trans (by norm_num)

lemma scale_of_logs {n : ℕ} {L l : ℝ} (hn : exp L = n) (hl : exp l = L)
    (hb : 10^60 ≤ l) :
    Scale n ⌊(n:ℝ)/(L*l^2)⌋₊ ⌈L/l⌉₊ L l := by
  have h1 : 1 ≤ l := by linarith
  have h2 : l ≤ L := by linarith [add_one_le_exp l]
  have h3 : 10^60 ≤ L := hb.trans h2
  have hmid : l^4 ≤ L := (exp_of_large hb (by decide : 4 ≤ 20)).trans hl.le
  have hhigh : L^20 ≤ n := (exp_of_large h3 le_rfl).trans hn.le
  have hpos : 0 < l := by linarith
  have hpos' := hpos.trans_le h2
  refine ⟨hn,hl,hb,hmid,hhigh,(div_le_iff₀ hpos).mp (Nat.le_ceil _),?_,?_,?_⟩
  · have h := (lt_div_iff₀ hpos).mp (show (⌈L/l⌉₊:ℝ) < (2*L)/l by
      refine (Nat.ceil_lt_add_one (by positivity)).trans_le ?_
      field_simp
      linarith)
    exact h.le
  · have h0 : 1 ≤ (n:ℝ)/(L*l^2) := by
      rw [one_le_div (by positivity)]
      calc
        _ ≤ L * L^2 := by gcongr
        _ = L^3 := by ring
        _ ≤ L^20 := pow_le_pow_right₀ (h1.trans h2) (by decide)
        _ ≤ _ := hhigh
    have h := Nat.lt_floor_add_one ((n:ℝ)/(L*l^2))
    have hfloor : 1 ≤ ⌊(n:ℝ)/(L*l^2)⌋₊ := Nat.le_floor (by simpa using h0)
    have hc : (1:ℝ) ≤ ⌊(n:ℝ)/(L*l^2)⌋₊ := by exact_mod_cast hfloor
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc _ L]
    exact (div_le_iff₀ (by positivity)).mp (by linarith)
  · rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem eventually_scale : ∀ᶠ n : ℕ in atTop,
    Scale n (layerSize n) (branches n) (log n) (log (log n)) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (10^60:ℝ))] with n hn hl hb
  exact scale_of_logs (exp_log (by positivity : 0 < (n:ℝ))) (exp_log hl) hb

variable {n s k : ℕ} {L l : ℝ}

namespace Scale
variable (c : Scale n s k L l)
include c

lemma l1 : 1 ≤ l := by linarith [c.big]
lemma lp : 0 < l := by linarith [c.l1]
lemma lL : l ≤ L := by linarith [c.expl,add_one_le_exp l]
lemma Lbig : 10^60 ≤ L := c.big.trans c.lL
lemma L1 : 1 ≤ L := c.l1.trans c.lL
lemma Lp : 0 < L := c.lp.trans_le c.lL
lemma np : (0:ℝ) < n := (exp_pos L).trans_eq c.expL
lemma Ln : L ≤ n := by linarith [c.expL,add_one_le_exp L]
lemma nbig : (10:ℝ)^60 ≤ n := c.Lbig.trans c.Ln
lemma l2 : l^2 ≤ L := (pow_le_pow_right₀ c.l1 (by decide : 2 ≤ 4)).trans c.mid

lemma dom {x : ℝ} (hx : x ≤ 10^60) {d : ℕ} (hd : d ≤ 19) :
    x * L^d ≤ n := by
  have hp := c.Lp
  calc
    _ ≤ L * L^d := mul_le_mul_of_nonneg_right (hx.trans c.Lbig) (by positivity)
    _ = L^(d+1) := by rw [pow_succ',mul_comm]
    _ ≤ L^20 := pow_le_pow_right₀ c.L1 (by omega)
    _ ≤ _ := c.high

lemma kpos : 1 ≤ k := by
  by_contra! h
  have he : k = 0 := by omega
  have hu := c.klo
  rw [he,Nat.cast_zero,zero_mul] at hu
  exact c.Lp.not_ge hu

lemma k1 : (1:ℝ) ≤ k := by exact_mod_cast c.kpos

lemma kL : (k:ℝ) ≤ L := by
  have hp := c.lp
  have h : (2:ℝ) ≤ l := by linarith [c.big]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k),c.khi]

lemma core : ((3*k+1:ℕ):ℝ) ≤ L := by
  have hk : (8:ℝ) ≤ l := by linarith [c.big]
  push_cast
  linarith [c.khi,c.k1,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) k)]

lemma subcore : ((3*k-2:ℕ):ℝ)*l ≤ 6*L := by
  have hp := c.kpos
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith [c.khi,c.lp]

lemma width : ((2*k+1:ℕ):ℝ)*l ≤ 5*L := by
  push_cast
  linarith [c.khi,c.lL]

lemma bmin : (n:ℝ) ≤ ((2*s:ℕ):ℝ) * L^2 := by
  have hp := c.Lp
  refine c.slo.trans ?_
  rw [sq L,← mul_assoc]
  gcongr
  exact c.l2

lemma bmax : 16*((2*s:ℕ):ℝ) ≤ n := by
  have h : (32:ℝ) ≤ L*l^2 := calc
    _ ≤ L := by linarith [c.Lbig]
    _ ≤ L*l^2 := le_mul_of_one_le_right c.Lp.le (one_le_pow₀ c.l1)
  push_cast
  linarith [c.shi,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s)]

lemma sdom {x : ℝ} (hx : x ≤ 10^55) {d : ℕ} (hd : d ≤ 17) :
    x * L^d ≤ s := by
  have hp := c.Lp
  have h1 := c.dom (x := 2*x) (by linarith) (show d+2 ≤ 19 by omega)
  rw [pow_add] at h1
  have h2 := c.bmin
  push_cast at h2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L^2)
  linarith

lemma fits : 3*k+1 ≤ s := by
  have h : L ≤ (s:ℝ) := by simpa using c.sdom (x := 1) (by norm_num) (by decide : 1 ≤ 17)
  exact_mod_cast c.core.trans h

end Scale
end
end BranchingScale

end Lemmata.SpanningTreeXcLowerBound
