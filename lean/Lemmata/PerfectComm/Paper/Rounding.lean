module

public import Lemmata.PerfectComm.Paper.Combine
public import Lemmata.PerfectComm.Paper.Budget

@[expose] public section

/-! Exact error budget and the single lost occurrence from rounding on only
one list. All inequalities are homogeneous in W. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {W : ℝ} {a b k e m t t' : ℕ}

def intermediate (t b : ℕ) := 2*t+b+5

namespace Merge

lemma scale (t b : ℕ) : 4*intermediate t b+5*b+20 = sparsity t b := by
  unfold intermediate sparsity
  omega

lemma shift (pw : 0 ≤ W) (time : t'+a+1 ≤ 2*t) :
    2 * (2:ℝ)^a * (W / 2^(2*t)) ≤ W / 2^t' := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) time) pw
  rw [pow_succ,pow_add] at cap
  linarith only [cap]

lemma one_loss (pw : 0 ≤ W) (pa : 1 ≤ a) (time : t'+a+1 ≤ 2*t) :
    (2:ℝ)^a * twiceLimit W t + W / 2^(2*t) ≤ W / 2^t' := by
  have two : (2:ℝ) ≤ 2^a := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) pa
  apply le_trans _ (shift pw time)
  rw [show twiceLimit W t = 5/4*(W / 2^(2*t)) by unfold twiceLimit; ring]
  have pos : 0 ≤ W / 2^(2*t) := by positivity
  linarith only [mul_le_mul_of_nonneg_right two pos,pos]

lemma exceptions (pw : 0 ≤ W) (mb : m ≤ 2^b) (eb : 2*t+2*b+8 ≤ e)
    (kb : 2*t+b+5 ≤ k) :
    8*(m:ℝ)^2*eta W e + (2+24*(m:ℝ))*(W/2^k) ≤ W/2^(2*t) := by
  have up : (m:ℝ) ≤ 2^b := by exact_mod_cast mb
  have pos : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have old : 8*(m:ℝ)^2*eta W e ≤ 5/32*(W/2^(2*t)) := by
    calc
      _ ≤ 8*((2:ℝ)^b)^2*(5*W/2^(2*t+2*b+8)) := by unfold eta; gcongr; norm_num
      _ = _ := by
        rw [pow_add,pow_add,mul_comm 2 b,pow_mul 2 b]
        field_simp
        ring
  have new : (2+24*(m:ℝ))*(W/2^k) ≤ 26/32*(W/2^(2*t)) := by
    calc
      _ ≤ (26*(2:ℝ)^b)*(W/2^(2*t+b+5)) :=
        mul_le_mul (by linarith) (div_le_div_of_nonneg_left pw (by positivity)
          (pow_le_pow_right₀ (by norm_num) kb)) (by positivity) (by positivity)
      _ = _ := by
        rw [pow_add,pow_add]
        field_simp
        ring
  linarith only [old,new,show 0 ≤ W/2^(2*t) by positivity]

variable {G : SimpleGraph α} {U Y V E : Finset α} {w : α → ℝ} {l s : Logbook α}

lemma rounding_cost (nn : NN w) (keep : ∀ x ∈ U, freq l x ≤ 2*freq s x+1) (a : ℕ) :
    Weighted.mass (damp w (2*a) s) U ≤ (2:ℝ)^a * Weighted.mass (damp w a l) U := by
  unfold Weighted.mass
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have le : a*freq l x ≤ a+2*a*freq s x := by
    linarith only [Nat.mul_le_mul_left a (keep x hx)]
  unfold damp
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((2:ℝ)^a),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (nn x)

lemma pay (h : Ready G w V m a t e Y l) (pa : 1 ≤ a) (time : t'+a+1 ≤ 2*t)
    (uy : U ⊆ Y) (small : 8*(m:ℝ)^2*eta (Weighted.mass w V) e + Weighted.mass w E ≤ Weighted.mass w V/2^(2*t))
    (keep : ∀ x ∈ U, x ∉ E → freq l x ≤ 2*freq s x+1) :
    Weighted.mass (damp w (2*a) s) U + 8*(m:ℝ)^2*eta (Weighted.mass w V) e ≤ Weighted.mass w V/2^t' := by
  have ok := rounding_cost (l:=l) (s:=s) (U:=U \ E) h.nn (fun x hx =>
    keep x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2) a
  have wle := ((damp_nn h.nn a l).mono (sdiff_subset.trans uy : U \ E ⊆ Y)).trans h.total
  have cost := ok.trans (mul_le_mul_of_nonneg_left wle (by positivity))
  linarith only [(damp_nn h.nn (2*a) s).diff U E,damp_total h.nn (2*a) s E,
    cost,small,one_loss h.pos.le pa time]

end Merge
end Lemmata.PerfectComm.Paper
