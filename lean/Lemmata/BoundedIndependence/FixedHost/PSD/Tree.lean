module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Block
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

open Split (time decay span limit spent loss span_pos span_mono time_pos time_le
  time_next decay_pos heat_relay discard loss_pos heat_under budget_step norm_step)
open Split (price_pos price_stop price_child block_price len_zero limit_le spent_le
  span_min decay_bound)

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]
  {τ : ℝ} {W : Forms I R} {g : Field I}

lemma tree (i : ℕ) (hτ : 0 < τ) (n : ℕ) {v : ℝ} (hv : 0 < v)
    {W : Forms I R} {g : Field I} (hw : Positive W)
    (hg : ∀ x, 0 ≤ g x) (hd : Dominates W g) :
    Fits (τ/4) (65536 * span i) n (diffuse v W)
      (fun w x => Split.price (span i) τ v n * heat v (W w) x) (decay n * len g) := by
  have hp := span_pos i
  induction n generalizing v W g with
  | zero =>
    refine Fits.empty (fun w => heat_nn hv.le (hw.nn w))
      (heat v g) (heat_nn hv.le hg) ?_ ?_
    · simpa [decay] using len_heat hv.le g
    · intro w x
      exact (hd.later hv.le w x).trans
        (le_add_of_nonneg_left (mul_nonneg (price_pos hτ hv _ _).le (heat_nn hv.le (hw.nn w) x)))
  | succ n ih =>
    by_cases hstop : v ≤ τ
    · refine Fits.empty (fun w => heat_nn hv.le (hw.nn w)) (fun _ => 0) (fun _ => le_rfl) ?_ ?_
      · rw [len_zero]
        exact mul_nonneg (decay_pos _).le (len_nn g)
      · intro w x
        rw [mul_zero,add_zero]
        exact le_mul_of_one_le_left (heat_nn hv.le (hw.nn w) x) (price_stop hp hv hstop _)
    have hc : Children I R (τ/4) (65536 * span i) n (span i) v
        (Split.price (span i) τ v n) := by
      intro j hj E G he hG hd'
      have hh : 0 < v - time (span i) v j := by linarith [time_le hp hv hj]
      exact (ih hh he hG hd').relax (fun w x => mul_le_mul_of_nonneg_right
        (price_child hp hv hτ hj n) (heat_nn hh.le (he.nn w) x)) le_rfl
    obtain ⟨F,hs,hm,hf⟩ := block hp hv (price_pos hτ hv _ _).le hw hg hd hc (i := i) le_rfl
    have he : time (span i) v i = v/2 := by rw [time]; field_simp
    rw [he] at hs hm hf
    let A := F.dampen (rho (v-v/2))
    have ht : 0 ≤ v-v/2 := by linarith
    have hA (w) : Smooth (A.slice w) (τ/4) (65536 * span i) (heat v (W w)) := by
      have hh := (hs w).later (by linarith) ht
      rw [heat_relay] at hh
      exact hh.widen (heat_nn hv.le (hw.nn w)) (by linarith) (by linarith) (limit_le i)
        (fun _ => le_rfl)
    have hu (w x) : A.form w x + rest v (v/2) W F w x = heat v (W w) x := by
      rw [show A.form w = heat (v-v/2) (F.slice w).mass from
        (F.slice w).mass_dampen _ (rho_sq ht)]
      unfold rest Split.rest
      ring
    refine ((hf.done (by linarith) (U := diffuse v W) hA hu)).relax ?_ ?_
    · intro w x
      exact block_price hp hv hτ n i (heat_nn hv.le (hw.nn w) x)
        (by linarith [hu w x,A.positive.nn w x])
    · have hdec : decay (n+1) = decay n * (1/2) := pow_succ _ _
      rw [hdec]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [spent_le i])
        (decay_pos n).le) (len_nn g)

lemma start (i : ℕ) {v : ℝ} (hv : 0 < v) (hw : Positive W)
    (hg : ∀ x, 0 ≤ g x) (hdom : Dominates W g) :
    ∃ (F : Bundle I R) (γ : Field I), (∀ x, 0 ≤ γ x) ∧
      len γ ≤ exp (-64*span i)*len g ∧
      (∀ w, Smooth (F.slice w) (v*exp (-300)/4) (65536*span i)
        (fun x => 128*span i*heat v (W w) x)) ∧
      (∀ w x, F.form w x ≤ heat v (W w) x) ∧
      ∀ w x, heat v (W w) x - F.form w x ≤ exp (-2)/4 * heat v (W w) x + norm2 w * γ x := by
  let d : ℕ := 128*2^i
  have hd : (d:ℝ) = 128*span i := by simp [d,span]
  have hp := span_pos i
  have ht : 0 < v*exp (-300) := by positivity
  obtain ⟨F,γ,hγ,hl,hs,hm,he⟩ := tree i ht d hv hw hg hdom
  rw [hd] at hs
  refine ⟨F,γ,hγ,hl.trans ?_,hs,hm,?_⟩
  · have hh := decay_bound d
    rw [hd,show -(128 * span i) / 2 = -64 * span i by ring] at hh
    exact mul_le_mul_of_nonneg_right hh (len_nn g)
  · have hh : Split.price (span i) (v * exp (-300)) v d ≤ exp (-2)/4 := by
      rw [Split.price,hd,show 2*(128*span i)/span i = 256 by field_simp; ring,
        show exp 256 * (v * exp (-300)) / v = exp 256 * exp (-300) by field_simp,
        ← Real.exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      have heq : exp (-2) = exp (256 + -300) * exp 42 := by rw [← Real.exp_add]; norm_num
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 42]) (Real.exp_pos _).le
    exact fun w x => (he w x).trans
      (add_le_add (mul_le_mul_of_nonneg_right hh (heat_nn hv.le (hw.nn w) x)) le_rfl)

end FixedHost.Rank.PSD
