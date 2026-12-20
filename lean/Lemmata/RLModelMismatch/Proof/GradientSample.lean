module

public import Lemmata.RL.Main

@[expose] public section

namespace Lemmata.RLModelMismatch.NonlinearGTD
open Lemmata.RL
open scoped RealInnerProductSpace
noncomputable section

/-- One observed error, current feature, discounted target derivative and current Hessian. -/
structure Observation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  d : ℝ
  φ : H
  B : H
  Hess : H →L[ℝ] H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Observation

def residual (o : Observation H) (w : H) := o.d - ⟪o.φ,w⟫

def fast (o : Observation H) (w : H) := o.residual w • o.φ

def slow (o : Observation H) (tdc : Bool) (w : H) :=
  (if tdc then o.d • o.φ - ⟪o.φ,w⟫ • o.B else ⟪o.φ,w⟫ • (o.φ - o.B)) -
    o.residual w • o.Hess w

def score (o : Observation H) (w : H) := 2*o.d*⟪o.φ,w⟫ - ⟪o.φ,w⟫^2

theorem tdc_step (o : Observation H) (w : H) : o.slow true w = o.slow false w + o.fast w := by
  simp only [slow,fast,residual,ite_true,Bool.false_eq_true,ite_false]
  module

/-- Coefficient bounds on the constrained set, including the operator norm of the Hessian. -/
structure Bounded (o : Observation H) (L : ℝ) : Prop where
  d : |o.d| ≤ L
  φ : ‖o.φ‖ ≤ L
  B : ‖o.B‖ ≤ L
  H : ∀ w, ‖o.Hess w‖ ≤ L * ‖w‖

/-- Finite-difference conditions between two feasible parameters, with displacement `v`.
The last hypothesis pairs the moving feature with a frozen weight. -/
structure Taylor (o u : Observation H) (v : H) (L : ℝ) : Prop where
  d : |u.d-o.d| ≤ L*‖v‖
  φ : ‖u.φ-o.φ‖ ≤ L*‖v‖
  td : |u.d-o.d-⟪o.B-o.φ,v⟫| ≤ L*‖v‖^2
  feature : ∀ w, |⟪u.φ-o.φ,w⟫-⟪o.Hess w,v⟫| ≤ L*‖v‖^2*‖w‖

variable {o u : Observation H} {v : H} {L R : ℝ}

lemma Bounded.resid (h : o.Bounded L) (w : H) : |o.residual w| ≤ L*(1+‖w‖) := by
  unfold residual
  apply (abs_sub ..).trans
  rw [mul_add,mul_one]
  exact add_le_add h.d ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right h.φ (norm_nonneg _)))

lemma Bounded.growth (h : o.Bounded L) (w : H) : ‖o.fast w‖ ≤ L^2*(1+‖w‖) := by
  rw [fast,norm_smul,Real.norm_eq_abs,show L^2*(1+‖w‖) = L*(1+‖w‖)*L by ring]
  have hl := (norm_nonneg _).trans h.φ
  exact mul_le_mul (h.resid _) h.φ (norm_nonneg _) (by positivity)

lemma fast_lip (h : o.Bounded L) (hu : u.Bounded L) (ht : o.Taylor u v L) (w : H) :
    ‖u.fast w-o.fast w‖ ≤ 2*L^2*(1+‖w‖)*‖v‖ := by
  have hl := (norm_nonneg _).trans h.φ
  have hr : |u.residual w-o.residual w| ≤ L*‖v‖*(1+‖w‖) := by
    rw [residual,residual,sub_sub_sub_comm,← inner_sub_left]
    apply (abs_sub ..).trans
    rw [mul_add,mul_one]
    exact add_le_add ht.d ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right ht.φ (norm_nonneg _)))
  rw [show u.fast w-o.fast w = (u.residual w-o.residual w) • u.φ + o.residual w • (u.φ-o.φ) by
    unfold fast; module]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [mul_le_mul hr hu.φ (norm_nonneg _) (by positivity),
    mul_le_mul (h.resid w) ht.φ (norm_nonneg _) (by positivity)]

lemma slow_lip (h : o.Bounded L) (tdc : Bool) {w z : H} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖o.slow tdc w-o.slow tdc z‖ ≤ L^2*(3+2*R)*‖w-z‖ := by
  have hl := (norm_nonneg _).trans h.φ
  have hr := (norm_nonneg _).trans hw
  have hm := (abs_real_inner_le_norm o.φ (w-z)).trans (mul_le_mul_of_nonneg_right h.φ (norm_nonneg _))
  let r := if tdc then -o.B else o.φ-o.B
  have hr' : ‖r‖ ≤ 2*L := by
    unfold r; split
    · rw [norm_neg]; linarith only [hl,h.B]
    · rw [two_mul]; exact (norm_sub_le ..).trans (add_le_add h.φ h.B)
  have he : o.slow tdc w-o.slow tdc z = ⟪o.φ,w-z⟫ • r -
      (o.residual w • o.Hess (w-z) - ⟪o.φ,w-z⟫ • o.Hess z) := by
    unfold slow residual r; rw [map_sub,inner_sub_right]; split <;> module
  rw [he]
  apply (norm_sub_le ..).trans
  apply (add_le_add le_rfl (norm_sub_le ..)).trans
  simp only [norm_smul,Real.norm_eq_abs]
  have ha := (h.resid w).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hl)
  have hb := (h.H z).trans (mul_le_mul_of_nonneg_left hz hl)
  linarith only [mul_le_mul hm hr' (norm_nonneg _) (by positivity),
    mul_le_mul ha (h.H (w-z)) (norm_nonneg _) (by positivity),mul_le_mul hm hb (norm_nonneg _) (by positivity)]

lemma slow_bound (h : o.Bounded L) (tdc : Bool) {w : H} (hw : ‖w‖ ≤ R) :
    ‖o.slow tdc w‖ ≤ L^2*(3+2*R)*R + L^2 := by
  have hr := (norm_nonneg _).trans hw
  have hz : ‖o.slow tdc 0‖ ≤ L^2 := by
    cases tdc
    · simp [slow]; positivity
    · simp only [slow,ite_true,map_zero,inner_zero_right,zero_smul,smul_zero,sub_zero,norm_smul,Real.norm_eq_abs,sq]
      exact mul_le_mul h.d h.φ (norm_nonneg _) ((abs_nonneg _).trans h.d)
  apply (norm_le_norm_sub_add _ (o.slow tdc 0)).trans
  apply add_le_add _ hz
  have he := slow_lip h tdc hw (show ‖(0:H)‖ ≤ R by simpa)
  rw [sub_zero w] at he
  exact he.trans (mul_le_mul_of_nonneg_left hw (by positivity))

/-- Quadratic remainder for the variational score, with the fast weight held fixed. -/
theorem score_model (h : o.Bounded L) (ht : o.Taylor u v L) {w : H} (hw : ‖w‖ ≤ R) :
    |u.score w-o.score w + 2*⟪o.slow false w,v⟫| ≤ L^2*(6*R+3*R^2)*‖v‖^2 := by
  have hl := (norm_nonneg _).trans h.φ
  have hr := (norm_nonneg _).trans hw
  let d := u.d-o.d
  let k := ⟪u.φ-o.φ,w⟫
  have he : u.score w-o.score w + 2*⟪o.slow false w,v⟫ =
      2 * ((d-⟪o.B-o.φ,v⟫)*⟪o.φ,w⟫ + o.residual w*(k-⟪o.Hess w,v⟫)) +
      (2*d*k-k^2) := by
    simp only [d,k,score,slow,Bool.false_eq_true,ite_false,inner_sub_left,real_inner_smul_left,residual]
    ring
  have hm := (abs_real_inner_le_norm o.φ w).trans (mul_le_mul h.φ hw (norm_nonneg _) hl)
  have hk : |k| ≤ L*‖v‖*R := (abs_real_inner_le_norm ..).trans (mul_le_mul ht.φ hw (norm_nonneg _) (by positivity))
  have ha := (h.resid w).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hl)
  have hb := (ht.feature w).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num : (0:ℝ) ≤ 2))
    (abs_sub ..)).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_pow]
  unfold d k at *
  linarith only [mul_le_mul ht.td hm (abs_nonneg _) (by positivity),
    mul_le_mul ha hb (abs_nonneg _) (by positivity),mul_le_mul ht.d hk (abs_nonneg _) (by positivity),
    pow_le_pow_left₀ (abs_nonneg _) hk 2]

end Observation
end
end Lemmata.RLModelMismatch.NonlinearGTD
