module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Schedule
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

namespace Improve
open Split

/-- Before step j the previous factor has small tail at the new cutoff. -/
def Ready (W : Field I) (u : ℝ) (j k : ℕ) : Prop :=
  ∃ (F : Frame I) (γ : Field I), (∀ x, 0 ≤ γ x) ∧
    len γ ≤ allowance (span (j+k)) j * len W ∧
    (∀ x, F.mass x ≤ heat (atTime u (k+1)) W x) ∧
    (∀ x, heat (atTime u (k+1)) W x - F.mass x ≤
      delta j * heat (atTime u (k+1)) W x + γ x) ∧
    ∀ x, F.tail (rho (tick u k)) (cap (span (j+k)) k) x ≤
      delta j^2 * heat (atTime u k) W x

/-- After step j the new factor is obtained by cutting the expansion of V. -/
def Built (W : Field I) (u : ℝ) (j k : ℕ) : Prop :=
  ∃ (V : Frame I) (γ : Field I), (∀ x, 0 ≤ γ x) ∧
    len γ ≤ allowance (span (j+k)) (j+1) * len W ∧
    V.mass = heat (atTime u (k+1)) W ∧
    ∀ x, V.tail (rho (tick u k)) (cap (span (j+k)) k) x ≤
      delta (j+1) * heat (atTime u k) W x + γ x

variable {W : Field I} {u : ℝ} {j k : ℕ}

lemma initial (hu : 0 < u) (hw : ∀ x, 0 ≤ W x) (k : ℕ) : Ready W u 0 k := by
  obtain ⟨F,γ,hγ,hl,hs,hm,he⟩ := Split.start k (time_positive hu (k+1)) hw
  refine ⟨F,γ,hγ,?_,hm,?_,?_⟩
  · rw [zero_add]
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ (len_nn W))
    rw [allowance,Real.exp_le_exp]
    linarith [span_pos 0]
  · simpa only [delta,show span 0 = 1 by rfl,mul_one] using he
  · intro x
    have hh := begin_tail hu k (heat_nn (time_positive hu (k+1)).le hw) hs x
    rw [heat_comp,time_step] at hh
    rwa [zero_add]

lemma improve (hu : 0 < u) (h : Ready W u j k) : Built W u j k := by
  obtain ⟨F,γ,hγ,hl,hm,he,ht⟩ := h
  have hb := (tick_pos hu k).le
  obtain ⟨V,hv,hv'⟩ := correct F hm hγ (delta_pos j).le he hb
    (L := cap (span (j+k)) k) (by rwa [heat_comp,time_step])
  refine ⟨V,fun x => 4*heat (tick u k) γ x,fun x => mul_nonneg (by norm_num)
    (heat_nn hb hγ x),?_,hv,?_⟩
  · rw [len_mul (by norm_num : (0:ℝ) ≤ 4)]
    refine (mul_le_mul_of_nonneg_left ((len_heat hb γ).trans hl) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (allowance_step _ _) (len_nn W)
  · rw [delta_step]
    rwa [heat_comp,time_step] at hv'

lemma advance (hu : 0 < u) (hw : ∀ x, 0 ≤ W x) (h : Built W u j (k+1)) :
    Ready W u (j+1) k := by
  obtain ⟨V,γ,hγ,hl,hv,ht⟩ := h
  have ha := (tick_pos hu (k+1)).le
  have hj : j+(k+1) = j+1+k := by omega
  rw [hj] at hl ht
  let F := V.cut (rho (tick u (k+1))) (cap (span (j+1+k)) (k+1))
  have hs : Smooth F (tick u (k+1)) (cap (span (j+1+k)) (k+1))
      (heat (atTime u (k+1)) W) := by
    have hh := smooth_cut (L := cap (span (j+1+k)) (k+1)) ha V
      (U := heat (atTime u (k+1+1)) W) (by rw [hv]; exact fun _ => le_rfl)
    rw [heat_comp,time_step] at hh
    exact hh
  have he : noise (rho (tick u (k+1))) V.mass = heat (atTime u (k+1)) W := by
    change heat (tick u (k+1)) V.mass = _
    rw [hv,heat_comp,time_step]
  refine ⟨F,γ,hγ,hl,?_,?_,?_⟩
  · intro x
    rw [← he]
    exact V.mass_cut _ _ (rho_sq ha) _
  · unfold Frame.tail at ht
    rw [he] at ht
    exact ht
  · intro x
    have hh := later_tail hu (j+1) k (heat_nn (time_positive hu (k+1)).le hw) hs x
    rwa [heat_comp,time_step] at hh

lemma build (hu : 0 < u) (hw : ∀ x, 0 ≤ W x) (j k : ℕ) : Built W u j k := by
  induction j generalizing k with
  | zero => exact improve hu (initial hu hw k)
  | succ j ih => exact improve hu (advance hu hw (ih (k+1)))

lemma finished (hu : 0 < u) (hw : ∀ x, 0 ≤ W x) (j : ℕ) :
    ∃ V : Frame I, len V.mass ≤ len W ∧
      heat (u/8) V.mass = heat u W ∧
      len (V.tail (rho (u/8)) (2*big*span j)) ≤ exp (-span j) * len W := by
  obtain ⟨V,γ,hγ,hl,hv,ht⟩ := build hu hw j 0
  have hb : tick u 0 = u/8 := by norm_num [tick,unit]
  have hc : cap (span (j+0)) 0 = 2*big*span j := by norm_num [cap,unit,dec]; ring
  have ha : atTime u 0 = u := by norm_num [atTime,unit]
  rw [hb,hc,ha] at ht
  refine ⟨V,?_,?_,?_⟩
  · rw [hv]
    exact len_heat (time_positive hu _).le _
  · rw [hv,← hb,heat_comp,time_step,ha]
  · have hh := len_mono (V.tail_nn _ · (rho_sq (show 0 ≤ u/8 by positivity)) _) ht
    refine hh.trans ((len_add _ _).trans ?_)
    rw [len_mul (delta_pos _).le]
    have he : delta (j+1) + allowance (span (j+0)) (j+1) ≤ exp (-span j) := by
      rw [delta,allowance,add_zero,span_step]
      have hp := span_min j
      have h1 : exp (-2*(span j*2)) ≤ exp (-span j) := Real.exp_le_exp.mpr (by linarith)
      have h2 : exp (4*(span j*2)-64*span j)*2 ≤ exp (-span j) := by
        have h := mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by
          linarith [Real.add_one_le_exp 1]) (Real.exp_pos (4*(span j*2)-64*span j)).le
        rw [← Real.exp_add] at h
        exact h.trans (Real.exp_le_exp.mpr (by linarith))
      linarith [Real.exp_pos (-span j)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (len_heat hu.le W) (delta_pos _).le) hl).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right he (len_nn W)

end Improve
end FixedHost.Rank
