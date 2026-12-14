module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Scale

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The final ratio test and the absolute errors. A coarse lower bound on
the one-omission mass by a central binomial coefficient suffices.
-/
namespace BranchingScale
open Real BranchingMean BranchingLayer BranchingFinite
noncomputable section
variable {n s k r : ℕ} {L l : ℝ}

lemma fair_bin (g j : ℕ) (h : j ≤ g) :
    bin g (1/2) j = (g.choose j:ℝ) / 2^g := by
  rw [bin,show (1:ℝ)-1/2 = 1/2 by norm_num,← pow_add,Nat.add_sub_of_le h,div_pow,one_pow]
  ring

lemma near_mode (g j h : ℕ) (hg : 2*j+h = g) :
    1 ≤ ((2*j:ℕ)+1:ℝ) * 2^h * bin g (1/2) j := by
  subst g
  have hm := bin_mode (g := 2*j) (s := j) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by push_cast; ring) (by omega)
  rw [fair_bin _ _ (by omega)] at hm
  rw [fair_bin _ _ (by omega),pow_add]
  have hc : ((2*j).choose j:ℝ) ≤ (2*j+h).choose j :=
    by exact_mod_cast Nat.choose_le_choose j (Nat.le_add_right _ _)
  refine hm.trans ?_
  field_simp
  gcongr

lemma ratio_test (k m g : ℕ) (h : m < g) (hx : (g:ℝ) - 2*m - 1 ≤ 3*(k:ℝ)+1)
    (hb : 4*((k:ℝ)^2+1/10)*(3*(k:ℝ)+1) ≤ (m:ℝ)+1) :
    ((k:ℝ)^2+1/10)*(bin g (1/2) (m+1)-bin g (1/2) m) ≤ bin g (1/2) m / 4 := by
  have hr := bin_ratio g (1/2) m h
  have hm := bin_nonneg g (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) m
  have he : (bin g (1/2) (m+1)-bin g (1/2) m)*((m:ℝ)+1) =
      bin g (1/2) m * ((g:ℝ)-2*m-1) := by linarith
  have hb' := (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 4*((k:ℝ)^2+1/10))).trans hb
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)+1)
  rw [mul_assoc _ (_ - _) _,he]
  linarith [mul_le_mul_of_nonneg_left hb' hm]

def noise (n : ℕ) := (1:ℝ)/(n:ℝ)^6
def tiny (n : ℕ) := (1:ℝ)/(n:ℝ)^8
def moment (L : ℝ) := ⌈12*L⌉₊

namespace Scale
variable (c : Scale n s k L l)
include c

lemma two_pow : (2:ℝ)^(3*k+1) ≤ n := by
  have h : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  calc
    _ ≤ (exp 1)^(3*k+1) := pow_le_pow_left₀ (by norm_num) h _
    _ = exp ((3*k+1:ℕ):ℝ) := by rw [← exp_nat_mul,mul_one]
    _ ≤ _ := (exp_monotone c.core).trans c.expL.le

lemma layer_lower : 1 ≤ (n:ℝ)^2 * layerMass s k 1 := by
  let m := s-(3*k+1)+1
  let g := 2*s-(3*k+1)
  have hk := c.kpos
  have hf := c.fits
  have he : 2*m+(3*k-1) = g := by unfold m g; omega
  have hm := near_mode g m (3*k-1) he
  have hb : 2*s ≤ n := by
    have hn := c.bmax
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) (2*s)] : ((2*s:ℕ):ℝ) ≤ n)
  have hj : 2*m+1 ≤ n := by unfold m; omega
  have h1 : ((2*m:ℕ)+1:ℝ) ≤ n := by exact_mod_cast hj
  have h2 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 3*k-1 ≤ 3*k+1 by omega)).trans c.two_pow
  have hle : ((2*m:ℕ)+1:ℝ) * 2^(3*k-1) ≤ (n:ℝ)^2 := by rw [sq]; gcongr
  exact hm.trans (mul_le_mul_of_nonneg_right hle
    (bin_nonneg _ (by norm_num) (by norm_num) _))

lemma masspos : 0 < layerMass s k 1 := by
  have h := c.layer_lower
  by_contra! h'
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (n:ℝ)) h']

lemma ratio : ((k:ℝ)^2 + 1/10) * (layerMass s k 2 - layerMass s k 1) ≤
    layerMass s k 1 / 4 := by
  let m := s-(3*k+1)+1
  let g := 2*s-(3*k+1)
  have hk := c.kpos
  have hf := c.fits
  have hg : m < g := by unfold m g; omega
  have hx : g ≤ 2*m+1+(3*k+1) := by unfold m g; omega
  have hx' : (g:ℝ) - 2*m - 1 ≤ 3*(k:ℝ)+1 := by
    have hu : (g:ℝ) ≤ 2*m+1+(3*k+1) := by exact_mod_cast hx
    linarith
  have h1 : (k:ℝ)^2+1/10 ≤ 2*L^2 := by
    have hv := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) c.kL 2
    linarith [one_le_pow₀ (n := 2) c.L1]
  have h2 := c.core
  push_cast at h2
  have h3 : (s:ℝ) ≤ m+(3*(k:ℝ)+1) := by
    exact_mod_cast (show s ≤ m+(3*k+1) by unfold m; omega)
  have hv : L ≤ L^3 := by simpa using (pow_le_pow_right₀ c.L1 (by decide : 1 ≤ 3))
  have hp := c.Lp
  have hb : 4*((k:ℝ)^2+1/10)*(3*(k:ℝ)+1) ≤ (m:ℝ)+1 := by
    calc
      _ ≤ 4*(2*L^2)*L := by gcongr
      _ ≤ _ := by linarith [c.sdom (x := 10) (by norm_num) (by decide : 3 ≤ 17)]
  exact ratio_test k m g hg hx' hb

lemma additive (hr : (r:ℝ) ≤ (n:ℝ)^3) :
    (r:ℝ)*((3*(k:ℝ)-1)*(3*(k:ℝ)*noise n)) ≤ layerMass s k 1/4 := by
  have hp := c.np
  have hk := c.k1
  have hL := c.Lp
  unfold noise
  calc
    _ ≤ (n:ℝ)^3 * ((3*L)*(3*L*(1/(n:ℝ)^6))) := by
      have ha : 3*(k:ℝ)-1 ≤ 3*L := by linarith [c.kL]
      have hz : 0 ≤ 3*(k:ℝ)-1 := by linarith
      have hkl := c.kL
      gcongr
    _ ≤ 1 / ((n:ℝ)^2*4) := by
      field_simp
      linarith [c.dom (x := 36) (by norm_num) (by decide : 2 ≤ 19)]
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [c.layer_lower]

lemma crit : (2:ℝ)^(3*k+1)*tiny n ≤ noise n := by
  have hp := c.np
  unfold tiny noise
  refine (mul_le_mul_of_nonneg_right c.two_pow (by positivity : (0:ℝ) ≤ 1/(n:ℝ)^8)).trans ?_
  field_simp
  linarith [c.nbig]

lemma moment_pos : 0 < moment L := Nat.ceil_pos.mpr (by have := c.Lp; positivity)

lemma moment_le : (moment L:ℝ) ≤ 13*L := by
  have h := c.Lp
  unfold moment
  linarith [c.L1,Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 12*L)]

lemma moment_ok : (2:ℝ)^(2*k+1)*(1/4)^moment L ≤ noise n := by
  have h1 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2*k+1 ≤ 3*k+1 by omega)).trans c.two_pow
  have h2 : (n:ℝ)^7 ≤ (4:ℝ)^moment L := by
    calc
      _ = exp (↑(7:ℕ)*L) := by rw [exp_nat_mul,c.expL]
      _ ≤ exp (↑(moment L) * 1) := by
        rw [exp_le_exp,mul_one]
        push_cast
        exact le_trans (by linarith [c.Lp] : 7*L ≤ 12*L) (Nat.le_ceil _)
      _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_one_four _
  have hp := c.np
  rw [div_pow,one_pow,noise]
  refine (mul_le_mul h1 (one_div_le_one_div_of_le (by positivity) h2)
    (by positivity) (by positivity)).trans ?_
  field_simp
  exact le_rfl

end Scale
end
end BranchingScale

end Lemmata.SpanningTreeXcLowerBound
