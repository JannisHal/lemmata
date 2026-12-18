module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Repair
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

open Split (span span_pos span_min span_step dec)
open Improve (atTime tick tick_pos cap big delta delta_pos delta_step unit time_positive
  time_step begin_tail later_tail)

def allowance (p : ℝ) (j : ℕ) := exp (10*span j - 64*p)

lemma delta_small (j : ℕ) : delta j ≤ 1 := by
  have he : exp (-2 * span j) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [span_pos j])
  rw [delta]
  linarith

lemma allowance_step (p : ℝ) (j : ℕ) :
    (17 / delta j) * allowance p j ≤ allowance p (j+1) := by
  have he : 68 ≤ exp (8*span j) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp 1] : 2 ≤ exp 1) 7
    rw [← Real.exp_nat_mul] at hh
    refine le_trans ?_ (Real.exp_le_exp.mpr (by norm_num; linarith [span_min j] :
      (↑(7:ℕ):ℝ)*1 ≤ 8*span j))
    norm_num at hh ⊢
    linarith
  rw [allowance,allowance,span_step,show 10*(span j*2)-64*p =
    10*span j + (10*span j-64*p) by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_le_iff₀ (delta_pos _),delta,← mul_div_assoc,← Real.exp_add,
    show 10*span j + -2*span j = 8*span j by ring]
  linarith

lemma allowance_end (j : ℕ) : delta (j+1) + allowance (span (j+0)) (j+1) ≤ exp (-span j) := by
  rw [delta,allowance,add_zero,span_step]
  have hp := span_min j
  have h1 : exp (-2*(span j*2)) ≤ exp (-span j) := Real.exp_le_exp.mpr (by linarith)
  have h2 : exp (10*(span j*2)-64*span j)*2 ≤ exp (-span j) := by
    have h := mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by
      linarith [Real.add_one_le_exp 1]) (Real.exp_pos (10*(span j*2)-64*span j)).le
    rw [← Real.exp_add] at h
    exact h.trans (Real.exp_le_exp.mpr (by linarith))
  linarith [Real.exp_pos (-span j)]

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]

def Ready (W : Forms I R) (g : Field I) (u : ℝ) (j k : ℕ) : Prop :=
  ∃ (F : Bundle I R) (γ : Field I), (∀ x, 0 ≤ γ x) ∧
    len γ ≤ allowance (span (j+k)) j * len g ∧
    (∀ w x, F.form w x ≤ heat (atTime u (k+1)) (W w) x) ∧
    (∀ w x, heat (atTime u (k+1)) (W w) x - F.form w x ≤
      delta j * heat (atTime u (k+1)) (W w) x + norm2 w * γ x) ∧
    ∀ w x, F.tail (rho (tick u k)) (cap (span (j+k)) k) w x ≤
      delta j^2 * heat (atTime u k) (W w) x

def Built (W : Forms I R) (g : Field I) (u : ℝ) (j k : ℕ) : Prop :=
  ∃ (V : Bundle I R) (γ : Field I), (∀ x, 0 ≤ γ x) ∧
    len γ ≤ allowance (span (j+k)) (j+1) * len g ∧
    (∀ w x, V.form w x ≤ heat (atTime u (k+1)) (W w) x) ∧
    ∀ w x, heat (atTime u k) (W w) x -
      (V.cut (rho (tick u k)) (cap (span (j+k)) k)).form w x ≤
      delta (j+1) * heat (atTime u k) (W w) x + norm2 w * γ x

variable {W : Forms I R} {g : Field I} {u : ℝ} {j k : ℕ}

lemma initial (hu : 0 < u) (hw : Positive W) (hg : ∀ x, 0 ≤ g x)
    (hd : Dominates W g) (k : ℕ) : Ready W g u 0 k := by
  obtain ⟨F,γ,hγ,hl,hs,hm,he⟩ := start k (time_positive hu (k+1)) hw hg hd
  refine ⟨F,γ,hγ,?_,hm,?_,?_⟩
  · rw [zero_add]
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ (len_nn g))
    rw [allowance,Real.exp_le_exp]
    linarith [span_pos 0]
  · simpa only [delta,show span 0 = 1 by rfl,mul_one] using he
  · intro w x
    have hh := begin_tail hu k (heat_nn (time_positive hu (k+1)).le (hw.nn w)) (hs w) x
    rw [heat_comp,time_step] at hh
    rwa [zero_add]

lemma improve (hu : 0 < u) (hw : Positive W) (h : Ready W g u j k) : Built W g u j k := by
  obtain ⟨F,γ,hγ,hl,hm,he,ht⟩ := h
  have hb := (tick_pos hu k).le
  have hp : 0 ≤ 17/delta j := by have := delta_pos j; positivity
  obtain ⟨V,hv,hv'⟩ := correct F (hw.diffuse (time_positive hu (k+1)).le)
    hm hγ (delta_pos j) (delta_small j) he hb (L := cap (span (j+k)) k)
    (by simpa only [diffuse,heat_comp,time_step] using ht)
  refine ⟨V,fun x => (17/delta j)*heat (tick u k) γ x,fun x => mul_nonneg hp
    (heat_nn hb hγ x),?_,hv,?_⟩
  · rw [len_mul hp]
    refine (mul_le_mul_of_nonneg_left ((len_heat hb γ).trans hl) hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (allowance_step _ _) (len_nn g)
  · rw [delta_step]
    simpa only [diffuse,heat_comp,time_step] using hv'

lemma advance (hu : 0 < u) (hw : Positive W) (h : Built W g u j (k+1)) :
    Ready W g u (j+1) k := by
  obtain ⟨V,γ,hγ,hl,hv,ht⟩ := h
  have ha := (tick_pos hu (k+1)).le
  have hj : j+(k+1) = j+1+k := by omega
  rw [hj] at hl ht
  let F := V.cut (rho (tick u (k+1))) (cap (span (j+1+k)) (k+1))
  have hs (w) : Smooth (F.slice w) (tick u (k+1)) (cap (span (j+1+k)) (k+1))
      (heat (atTime u (k+1)) (W w)) := by
    have hh := smooth_cut (L := cap (span (j+1+k)) (k+1)) ha (V.slice w)
      (U := heat (atTime u (k+1+1)) (W w)) (hv w)
    rw [heat_comp,time_step] at hh
    exact hh
  refine ⟨F,γ,hγ,hl,?_,ht,?_⟩
  · intro w x
    have hh := heat_mono ha (hv w) x
    rw [heat_comp,time_step] at hh
    exact ((V.slice w).mass_cut _ _ (rho_sq ha) _).trans hh
  · intro w x
    have hh := later_tail hu (j+1) k (heat_nn (time_positive hu (k+1)).le (hw.nn w)) (hs w) x
    rwa [heat_comp,time_step] at hh

lemma build (hu : 0 < u) (hw : Positive W) (hg : ∀ x, 0 ≤ g x)
    (hd : Dominates W g) (j k : ℕ) : Built W g u j k := by
  induction j generalizing k with
  | zero => exact improve hu hw (initial hu hw hg hd k)
  | succ j ih => exact improve hu hw (advance hu hw (ih (k+1)))

lemma finished (hu : 0 < u) (hw : Positive W) (hg : ∀ x, 0 ≤ g x)
    (hd : Dominates W g) (j : ℕ) :
    ∃ (V : Bundle I R) (G H : Field I), (∀ x, 0 ≤ G x) ∧ len G ≤ len g ∧
      (∀ x, 0 ≤ H x) ∧ len H ≤ exp (-span j) * len g ∧ Dominates V.form G ∧
      ∀ w x, 0 ≤ heat u (W w) x - (V.cut (rho (u/8)) (2*big*span j)).form w x ∧
        heat u (W w) x - (V.cut (rho (u/8)) (2*big*span j)).form w x ≤ norm2 w * H x := by
  obtain ⟨V,γ,hγ,hl,hv,ht⟩ := build hu hw hg hd j 0
  have hb : tick u 0 = u/8 := by norm_num [tick,unit]
  have hc : cap (span (j+0)) 0 = 2*big*span j := by norm_num [cap,unit,dec]; ring
  have ha : atTime u 0 = u := by norm_num [atTime,unit]
  rw [hb,hc,ha] at ht
  have ha' := (time_positive hu (0+1)).le
  let G := heat (atTime u (0+1)) g
  let H := fun x => delta (j+1) * heat u g x + γ x
  refine ⟨V,G,H,heat_nn ha' hg,len_heat ha' _,fun x => add_nonneg
    (mul_nonneg (delta_pos _).le (heat_nn hu.le hg x)) (hγ x),?_,?_,?_⟩
  · refine (len_add _ _).trans ?_
    rw [len_mul (delta_pos _).le]
    refine (add_le_add (mul_le_mul_of_nonneg_left (len_heat hu.le g) (delta_pos _).le) hl).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (allowance_end j) (len_nn g)
  · exact fun w x => (hv w x).trans (hd.later ha' w x)
  · intro w x
    constructor
    · apply sub_nonneg.mpr
      have hh := heat_mono (tick_pos hu 0).le (hv w) x
      rw [heat_comp,time_step,ha,hb] at hh
      exact ((V.slice w).mass_cut _ _ (rho_sq (by positivity : 0 ≤ u/8)) _).trans hh
    · have hh : heat u (W w) x ≤ norm2 w * heat u g x := hd.later hu.le w x
      refine (ht w x).trans ?_
      unfold H
      linarith [mul_le_mul_of_nonneg_left hh (delta_pos (j+1)).le]

/-- Matrix factorization with a dimension-free L² bound. The last noise
step is exposed for Hilbert-valued fourth-norm approximation. -/
theorem smooth_factor (hu : 0 < u) (hw : Positive W) (hg : ∀ x, 0 ≤ g x)
    (hd : Dominates W g) (j : ℕ) :
    ∃ (F : Bundle I R) (H : Field I), (∀ x, 0 ≤ H x) ∧ len H ≤ exp (-span j) * len g ∧
      (∀ w, len (F.form w) ≤ exp (2*big*span j) * norm2 w * len g) ∧
      ∀ w x, 0 ≤ heat u (W w) x - ((F.slice w).smoothed (u/16)).mass x ∧
        heat u (W w) x - ((F.slice w).smoothed (u/16)).mass x ≤ norm2 w * H x := by
  obtain ⟨V,G,H,_,hl,hH,hH',hv,ht⟩ := finished hu hw hg hd j
  let L := 2*big*span j
  let F := V.preCut (u/16) L
  have he (w) : ((F.slice w).smoothed (u/16)).mass =
      (V.cut (rho (u/8)) L).form w := by
    rw [show F.slice w = (V.slice w).preCut (u/16) L by rfl,Frame.smooth_preCut,
      show u/16+u/16 = u/8 by ring]
    rfl
  refine ⟨F,H,hH,hH',?_,fun w x => by rw [he]; exact ht w x⟩
  intro w
  have hn := len_mono (V.positive.nn w) (hv w)
  rw [len_mul (norm2_nn w)] at hn
  rw [mul_assoc]
  exact ((V.slice w).len_preCut (by positivity : 0 ≤ u/16) L).trans
    (mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hl (norm2_nn w)))
      (Real.exp_pos _).le)

end FixedHost.Rank.PSD
