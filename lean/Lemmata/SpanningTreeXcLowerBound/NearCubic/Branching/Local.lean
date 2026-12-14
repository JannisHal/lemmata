module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Bin

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Uniform local bounds at every intermediate size of the pruning process.
We take a direct exponential tilt with ratio exp(1/(8 L)).
-/
namespace BranchingScale
open Real BranchingSpread BranchingPrune
noncomputable section

def K (L : ℝ) := ⌈128*L^2⌉₊
def epsilon (n : ℕ) (L : ℝ) := 10^6 * L^4 / n
def gamma (n : ℕ) := (1:ℝ)/(n:ℝ)^14
def failure (n : ℕ) := (1:ℝ)/(n:ℝ)^12
def kappa (L l : ℝ) := L*l^2/32
def rounds (l : ℝ) := ⌈2*l⌉₊
def trials (L : ℝ) := ⌈16*L⌉₊
def bias (L l : ℝ) := l/(32*L)
def tilt (L : ℝ) := exp (1/(8*L))

variable {n s k g : ℕ} {L l : ℝ}
namespace Scale
variable (c : Scale n s k L l)
include c

lemma K_le : (K L:ℝ)+1 ≤ 130*L^2 := by
  unfold K
  linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 128*L^2),one_le_pow₀ (n := 2) c.L1]

lemma tilt_ge : 1 ≤ tilt L := by
  have hp := c.Lp
  exact one_le_exp_iff.mpr (by positivity)

lemma tilt_cap {t : ℝ} (ht : 0 < t) : (t/(t*tilt L))^(K L+1) < gamma n := by
  have hp := c.Lp
  have hL : 14*L < (↑(K L+1:ℕ):ℝ)*(1/(8*L)) := by
    push_cast
    field_simp
    have hh : 128*L^2 ≤ (K L:ℝ) := Nat.le_ceil _
    linarith [sq_nonneg L]
  rw [show t/(t*tilt L) = (tilt L)⁻¹ by unfold tilt; field_simp,inv_pow,gamma,one_div]
  apply (inv_lt_inv₀ (by unfold tilt; positivity) (by have := c.np; positivity)).mpr
  rw [tilt,← exp_nat_mul,← c.expL,← exp_nat_mul,exp_lt_exp]
  simpa using hL

lemma tilt_small : tilt L^(3*k-2+1) ≤ 4 := by
  have hp := c.Lp
  rw [tilt,← exp_nat_mul]
  refine le_trans (exp_monotone ?_) exp_one_four
  have hc : ((3*k-2+1:ℕ):ℝ) ≤ L :=
    le_trans (by exact_mod_cast (show 3*k-2+1 ≤ 3*k+1 by omega)) c.core
  field_simp
  linarith

lemma bias_pos : 0 < bias L l := by
  have h := c.Lp
  have h' := c.lp
  unfold bias
  positivity

lemma bias_le : bias L l ≤ 1/2 := by
  have h := c.Lp
  rw [bias,div_le_iff₀ (by positivity)]
  linarith [c.lL]

lemma bias_small : 2*((3*k-2:ℕ):ℝ)*bias L l ≤ 1/2 := by
  have h := c.Lp
  unfold bias
  field_simp
  linarith [c.subcore]

lemma bias_pow : 1/2 ≤ (1-2*bias L l)^(3*k-2) := by
  have hu := one_add_mul_le_pow (show -2 ≤ -(2*bias L l) by linarith [c.bias_le]) (3*k-2)
  rw [← sub_eq_add_neg] at hu
  linarith [c.bias_small]

lemma kappa_ge : 1 ≤ kappa L l := by
  have hu := le_mul_of_one_le_right c.Lp.le (one_le_pow₀ (n := 2) c.l1)
  unfold kappa
  linarith [c.Lbig]

lemma kappa_pos : 0 < kappa L l := by linarith [c.kappa_ge]

lemma kappa_le : kappa L l ≤ (16:ℝ)^rounds l := by
  have hL := c.Lp
  calc
    _ ≤ L^2 := by unfold kappa; nlinarith [c.l2]
    _ = exp (2*l) := by rw [two_mul,exp_add,c.expl,sq]
    _ ≤ exp ((rounds l:ℝ)*1) := exp_monotone (by rw [mul_one]; exact Nat.le_ceil _)
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_four]) _

lemma rounds_pos : 0 < rounds l := Nat.ceil_pos.mpr (by have := c.lp; positivity)

lemma small_draw : 128*16/kappa L l ≤ 1 := by
  have h := le_mul_of_one_le_right c.Lp.le (one_le_pow₀ (n := 2) c.l1)
  rw [div_le_one c.kappa_pos,kappa]
  linarith [c.Lbig]

lemma log_upper : log ((n:ℝ)+1) ≤ 2*L := by
  have he : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith [c.nbig]
  have h := log_le_log (by positivity) he
  rw [log_pow,← c.expL,log_exp] at h
  rw [← c.expL]
  simpa using h

lemma budget_le : budget (rounds l) (trials L) n ≤ 500*L*l := by
  have hl := c.lp
  have hL := c.Lp
  have ht : (rounds l:ℝ) ≤ 3*l := by
    unfold rounds
    linarith [c.l1,Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2*l)]
  have hx : (trials L:ℝ) ≤ 17*L := by
    unfold trials
    linarith [c.L1,Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 16*L)]
  have hj : (n:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hg := c.log_upper
  have hgn : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  unfold budget
  calc
    _ ≤ 2*(3*l)*(2*L) + 4*(3*l)*(17*L)*1 := by gcongr
    _ ≤ _ := by linarith [mul_pos hl hL]

lemma rate_budget : budget (rounds l) (trials L) n * (128*16/kappa L l) ≤ 1/2 := by
  have hl := c.lp
  have hL := c.Lp
  have hp := c.kappa_pos
  refine (mul_le_mul_of_nonneg_right c.budget_le (by positivity :
    (0:ℝ) ≤ 128*16/kappa L l)).trans ?_
  unfold kappa
  field_simp
  linarith [c.big]

lemma trial_error : (n:ℝ)*(1/16)^trials L ≤ failure n := by
  have hp := c.np
  have h2 : (n:ℝ)^13 ≤ (16:ℝ)^trials L := by
    calc
      _ = exp (↑(13:ℕ)*L) := by rw [exp_nat_mul,c.expL]
      _ ≤ exp (↑(trials L) * 1) := by
        rw [exp_le_exp,mul_one]
        push_cast
        exact le_trans (by linarith [c.Lp] : 13*L ≤ 16*L) (Nat.le_ceil _)
      _ ≤ _ := by
        rw [exp_nat_mul]
        exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_four]) _
  rw [div_pow,one_pow,failure]
  refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h2) hp.le).trans ?_
  field_simp
  exact le_rfl

lemma s_pos : (0:ℝ) < s := by
  have hf := c.fits
  exact_mod_cast (show 0 < s by omega)

lemma log_gamma : -log (gamma n / 2) ≤ 15*L := by
  have hn := c.np
  have hg : log (n:ℝ) = L := by rw [← c.expL,log_exp]
  rw [gamma,log_div (by positivity) (by norm_num),one_div,log_inv,log_pow,hg]
  push_cast
  have ht : log 2 ≤ L := by
    rw [← hg]
    exact log_le_log (by norm_num) (by linarith [c.nbig])
  linarith

variable (hg : (n:ℝ) ≤ 2*g) (hgn : g ≤ n)
include hg

lemma g_pos : (0:ℝ) < g := by linarith [c.np]

lemma t_pos : 0 < (s:ℝ)/g := div_pos c.s_pos (c.g_pos hg)

lemma t_lt : (s:ℝ)/g < 1 := by
  have hb := c.bmax
  push_cast at hb
  rw [div_lt_one (c.g_pos hg)]
  linarith [c.np]

lemma t_upper : 16*((s:ℝ)/g) ≤ 1/kappa L l := by
  have hp := c.g_pos hg
  have hl := c.lp
  have hL := c.Lp
  unfold kappa
  field_simp
  linarith [c.shi]

lemma sigma_upper : (s:ℝ)/g * tilt L ≤ 1/kappa L l := by
  have h₁ : tilt L ≤ 4 := by
    have he := pow_le_pow_right₀ c.tilt_ge (show 1 ≤ 3*k-2+1 by omega)
    rw [pow_one] at he
    exact he.trans c.tilt_small
  linarith [mul_le_mul_of_nonneg_left h₁ (c.t_pos hg).le,c.t_upper hg,c.t_pos hg]

lemma sigma_decay : ((s:ℝ)/g * tilt L)^(3*k-2+1) ≤
    1/kappa L l * ((s:ℝ)/g * (1-2*bias L l))^(3*k-2) := by
  let t := (s:ℝ)/g
  have ht : 0 < t := c.t_pos hg
  have ht' : 16*t ≤ 1/kappa L l := c.t_upper hg
  have hk := c.kappa_pos
  rw [mul_pow,mul_pow,pow_succ]
  change t^(3*k-2)*t*tilt L^(3*k-2+1) ≤ 1/kappa L l * (t^(3*k-2)*(1-2*bias L l)^(3*k-2))
  calc
    _ ≤ t^(3*k-2)*t*4 := mul_le_mul_of_nonneg_left c.tilt_small (by positivity)
    _ ≤ (16*t) * (t^(3*k-2)*(1/2)) := by linarith [mul_pos (pow_pos ht (3*k-2)) ht]
    _ ≤ _ := mul_le_mul ht' (mul_le_mul_of_nonneg_left c.bias_pow (by positivity))
      (by positivity) (by positivity)

lemma margin : (n:ℝ) ≤ 4*((g-(3*k-2):ℕ):ℝ) := by
  have hle : ((3*k-2:ℕ):ℝ) ≤ L :=
    le_trans (by exact_mod_cast (show 3*k-2 ≤ 3*k+1 by omega)) c.core
  have h4 : 4*L ≤ n := by simpa using c.dom (x := 4) (by norm_num) (by decide : 1 ≤ 19)
  have ha : 3*k-2 ≤ g := by exact_mod_cast (by linarith : ((3*k-2:ℕ):ℝ) ≤ g)
  rw [Nat.cast_sub ha]
  linarith

include hgn

lemma count_bound : (K L:ℝ) + (-log (gamma n/2))/(((s:ℝ)/g)*bias L l^2) ≤
    ((g-(3*k-2):ℕ):ℝ)*epsilon n L := by
  have hp := c.g_pos hg
  have hn := c.np
  have hl := c.lp
  have hL := c.Lp
  have hs := c.s_pos
  have h₁ : (g:ℝ) ≤ 2*s*L*l^2 := by
    have h := c.slo
    push_cast at h
    exact (show (g:ℝ) ≤ n by exact_mod_cast hgn).trans h
  have h₂ : (-log (gamma n/2))/(((s:ℝ)/g)*bias L l^2) ≤ 30720*L^4 := by
    refine (div_le_div_of_nonneg_right c.log_gamma
      (by have := c.bias_pos; positivity : (0:ℝ) ≤ (s:ℝ)/g*bias L l^2)).trans ?_
    unfold bias
    field_simp
    linarith
  have h₃ : 10^6*L^4/4 ≤ ((g-(3*k-2):ℕ):ℝ)*epsilon n L := by
    unfold epsilon
    field_simp
    linarith [c.margin hg]
  have h₄ := pow_le_pow_right₀ c.L1 (by decide : 2 ≤ 4)
  linarith [c.K_le,sq_nonneg L]

def localParameters : LocalParameters n g s (3*k-2) (K L) (epsilon n L) (gamma n) (failure n) where
  t := s/(g:ℝ)
  z := bias L l
  σ := s/(g:ℝ) * tilt L
  κ := kappa L l
  A := 16
  T := rounds l
  X := trials L
  tpos := c.t_pos hg
  tlt := c.t_lt hg
  mul_t := by have := c.g_pos hg; field_simp
  zpos := c.bias_pos
  zle := c.bias_le
  zsmall := c.bias_small
  reserve := le_mul_of_one_le_right (c.t_pos hg).le c.tilt_ge
  cap := c.tilt_cap (c.t_pos hg)
  count := c.count_bound hg hgn
  σle := c.sigma_upper hg
  decay := c.sigma_decay hg
  A1 := by norm_num
  κ1 := c.kappa_ge
  maxκ := c.kappa_le
  Tpos := c.rounds_pos
  psmall := c.small_draw
  rate := c.rate_budget
  error := c.trial_error

end Scale
end
end BranchingScale

end Lemmata.SpanningTreeXcLowerBound
