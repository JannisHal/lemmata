module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Pool

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Estimate all four terms in BranchingCore.expense. The numerical lists use
w = 1/(6k), which satisfies (2k+1)w ≤ 1/2. In particular each listed pair
is charged on the two specified positions, without a factor for the width.
-/

namespace BranchingScale
open Real BranchingCore BranchingLists BranchingMoment
noncomputable section

def w (k : ℕ) := (1:ℝ)/(6*k)
def th (k : ℕ) (L : ℝ) := theta (moment L) (w k)
def P (k : ℕ) := (rate k (w k))^2
def Q (k : ℕ) := P k * rate ((k:ℝ)^2) (w k)
def pairCost (s k : ℕ) (L : ℝ) := chance (P k) (th k L) (2*s)

variable {n s k r : ℕ} {L l : ℝ}
namespace Scale
variable (c : Scale n s k L l)
include c

lemma kp : (0:ℝ) < k := by linarith [c.k1]
lemma bp : (0:ℝ) < ((2*s:ℕ):ℝ) := by have := c.s_pos; push_cast; positivity
lemma wp : 0 < w k := by have := c.kp; unfold w; positivity
lemma wle : w k ≤ 1 := by rw [w,div_le_one (by have := c.kp; positivity)]; linarith [c.k1]

lemma wsmall : ((2*k+1:ℕ):ℝ)*w k ≤ 1/2 := by
  have hp := c.kp
  unfold w
  push_cast
  field_simp
  linarith [c.k1]

lemma accurate : 2 ≤ 1000*(k:ℝ)*w k := by
  have hp := c.kp
  unfold w
  field_simp
  norm_num

lemma th_pos : 0 < th k L := theta_pos c.moment_pos c.wp

lemma rate_le : rate k (w k) ≤ 10^8 := by
  have hk := c.kp
  have he : 1000*k*w k = 1000/6 := by unfold w; field_simp
  rw [rate,he]
  norm_num

lemma P_le : P k ≤ 10^16 := by
  have hn : 0 ≤ rate k (w k) := by unfold rate; positivity
  exact (pow_le_pow_left₀ hn c.rate_le 2).trans (by norm_num)

lemma Q_le : Q k ≤ 10^24*L^2 := by
  have hk := c.kp
  have he : 1000*(k:ℝ)^2*w k = 1000*k/6 := by unfold w; field_simp
  have h : rate ((k:ℝ)^2) (w k) ≤ 10^8*L^2 := by
    rw [rate,he]
    linarith [pow_le_pow_left₀ hk.le c.kL 2,one_le_pow₀ (n := 2) c.L1]
  have hn : 0 ≤ rate ((k:ℝ)^2) (w k) := by unfold rate; positivity
  refine (mul_le_mul c.P_le h hn (by norm_num)).trans ?_
  exact le_of_eq (by ring)

lemma inv_bound : 1 / (((2*s:ℕ):ℝ)*th k L) ≤ 10^5*L^4/n := by
  have hp := c.Lp
  have hl := c.lp
  have hn := c.np
  have hb := c.bp
  have hk := c.kp
  have hq : (0:ℝ) < moment L := by exact_mod_cast c.moment_pos
  have hu : (moment L:ℝ)*(k:ℝ)^2*n ≤ (13*L)*(k:ℝ)^2*(((2*s:ℕ):ℝ)*L*l^2) := by
    have := c.moment_le
    have := c.slo
    gcongr
  have hv : ((k:ℝ)*l)^2 ≤ (2*L)^2 := pow_le_pow_left₀ (by positivity) c.khi 2
  have hz := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ ((2*s:ℕ):ℝ)*L^2)
  unfold th theta rho w
  field_simp
  linarith [show 0 ≤ ((2*s:ℕ):ℝ)*L^4 by positivity]

lemma size : ((2*k+1:ℕ):ℝ) ≤ ((2*s:ℕ):ℝ)*th k L := by
  have ht := c.th_pos
  have hb := c.bp
  have hn := c.np
  have hp := c.Lp
  have hu : ((2*k+1:ℕ):ℝ) ≤ L :=
    le_trans (by exact_mod_cast (show 2*k+1 ≤ 3*k+1 by omega)) c.core
  have hz : L * (1/(((2*s:ℕ):ℝ)*th k L)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left c.inv_bound hp.le).trans ?_
    field_simp
    linarith [c.dom (x := 10^5) (by norm_num) (by decide : 5 ≤ 19)]
  rw [mul_one_div,div_le_one (by positivity)] at hz
  exact hu.trans hz

lemma pair_upper : pairCost s k L ≤ 10^28 * L^8/(n:ℝ)^2 := by
  have hp := c.Lp
  have hn := c.np
  have hb := c.bp
  have ht := c.th_pos
  have he : 2/(((2*s:ℕ):ℝ)*th k L) ≤ 2*(10^5*L^4/n) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left c.inv_bound (by norm_num)
  unfold pairCost chance
  calc
    _ ≤ 10^16 * (2*(10^5*L^4/n))^2 := mul_le_mul c.P_le
      (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by norm_num)
    _ ≤ _ := by field_simp; norm_num

omit c in
lemma pair_nn : 0 ≤ pairCost s k L :=
  chance_nn (sq_nonneg _) _ _

lemma strands : ((2*s:ℕ):ℝ)*(delta n L * pairCost s k L)^k ≤ 1/8 := by
  have hp := c.Lp
  have hn := c.np
  have hn' : 0 ≤ pairCost s k L := pair_nn
  have h₁ : delta n L * pairCost s k L ≤ 1/(8*L) := by
    refine (mul_le_mul c.delta_le c.pair_upper hn' c.limit_pos.le).trans ?_
    unfold limit
    field_simp
    linarith [c.Lbig]
  have h₂ : (n:ℝ) ≤ L^k := by
    rw [← c.expL,← c.expl,← exp_nat_mul,exp_le_exp,c.expl]
    exact c.klo
  have h₃ : ((2*s:ℕ):ℝ) ≤ n := by linarith [c.bmax]
  have h₄ : 8 ≤ (8:ℝ)^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) c.kpos
  refine (mul_le_mul (h₃.trans h₂)
    (pow_le_pow_left₀ (mul_nonneg (by positivity) hn') h₁ k)
    (by positivity) (by positivity)).trans ?_
  rw [div_pow,one_pow,mul_pow]
  field_simp
  exact h₄

lemma collisions : ((3*k+1:ℕ):ℝ) * (((3*k+1:ℕ):ℝ)/((2*s:ℕ):ℝ)) ≤ 1/8 := by
  have hp := c.Lp
  have hb := c.bp
  have hh := c.core
  calc
    _ ≤ L * (L / ((2*s:ℕ):ℝ)) := by gcongr
    _ ≤ _ := by
      field_simp
      push_cast
      linarith [c.sdom (x := 8) (by norm_num) (by decide : 2 ≤ 17)]

variable (hr : (r:ℝ) ≤ target n L)
include hr

lemma large_lists : (r:ℝ) * (Q k * (((2*k+1:ℕ):ℝ)/(((2*s:ℕ):ℝ)*th k L))^3) ≤ 1/8 := by
  have hp := c.Lp
  have hn := c.np
  have hl := c.lp
  have hb := c.bp
  have ht := c.th_pos
  have hR := (Nat.cast_nonneg _).trans hr
  have hdec : ((2*k+1:ℕ):ℝ)/(((2*s:ℕ):ℝ)*th k L) ≤ (5*L/l)*(10^5*L^4/n) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul ((le_div_iff₀ hl).mpr c.width) c.inv_bound (by positivity) (by positivity)
  have hQ : 0 ≤ Q k := by unfold Q P rate; positivity
  have hu := c.Q_le
  calc
    _ ≤ target n L * ((10^24*L^2)*((5*L/l)*(10^5*L^4/n))^3) := by gcongr
    _ ≤ _ := by
      unfold target
      field_simp
      have h3 : l ≤ l^3 := by simpa using pow_le_pow_right₀ c.l1 (by decide : 1 ≤ 3)
      linarith [c.big]

lemma paid_labels : (r:ℝ)*((labelsMax L:ℝ)/((2*s:ℕ):ℝ)) ≤ limit n L := by
  have hp := c.Lp
  have hn := c.np
  have hb := c.bp
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (c.cap_real hr) hb.le).trans ?_
  unfold limit
  field_simp
  simpa only [mul_comm (L^2)] using c.bmin

lemma joint : (k:ℝ)*(((r:ℝ)*((labelsMax L:ℝ)/((2*s:ℕ):ℝ)) +
    2*limit n L)*pairCost s k L) ≤ 1/8 := by
  have hp := c.Lp
  have hn := c.np
  have hb := c.bp
  have hm := c.paid_labels hr
  have hkl := c.kL
  have hu := c.pair_upper
  have hcost : 0 ≤ pairCost s k L := pair_nn
  have hlm := c.limit_pos
  calc
    _ ≤ L * ((limit n L + 2*limit n L)*(10^28*L^8/(n:ℝ)^2)) := by gcongr
    _ ≤ _ := by
      unfold limit
      field_simp
      linarith [c.Lbig]

theorem expense_lt : expense k r (2*s) (labelsMax L) (delta n L)
    (th k L) (P k) (Q k) (limit n L) < 1 := by
  unfold expense
  have h := add_le_add (add_le_add (add_le_add c.collisions (c.large_lists hr))
      (c.joint hr)) c.strands
  exact lt_of_le_of_lt h (by norm_num)

end Scale
end
end BranchingScale

end Lemmata.SpanningTreeXcLowerBound
