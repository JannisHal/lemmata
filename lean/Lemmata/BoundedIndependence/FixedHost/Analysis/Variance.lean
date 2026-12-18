module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Tilt
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

/-!
Dropping the nonconstant part of one expansion costs at most 2/5
of the original L² norm, uniformly in the dimension and the duration.
-/
def rootField (W : Field I) : Field I := fun x => √(W x)

omit [DecidableEq I] [Fintype I] in
lemma root_mass {W : Field I} (hw : ∀ x, 0 ≤ W x) :
    (Frame.single (rootField W)).mass = W := by
  funext x
  rw [Frame.mass_single,rootField,Real.sq_sqrt (hw x)]

lemma cut_zero (F : Frame I) (a : ℝ) (x : Cube I) :
    (F.cut a 0).mass x = ∑ j : F.J, noise a (F.val j) x ^ 2 := by
  rw [Frame.cut,Frame.mass_expand]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single ∅]
  · simp [partial_empty]
  · intro U _ hu
    have hh := Nat.cast_pos (α := ℝ) |>.mpr
      (card_pos.mpr (nonempty_iff_ne_empty.mpr hu))
    rw [ite_eq_right (not_le.mpr hh)]
    simp
  · simp

lemma variance_scalar (x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (27*s^2) * (x^2-2*s*x) ≤ x^4 := by
  have hp := mul_nonneg (mul_nonneg hx (show 0 ≤ x + 6*s by positivity))
    (sq_nonneg (x-3*s))
  linarith

lemma variance_point {W : Field I} (hw : ∀ x, 0 ≤ W x) {a : ℝ} (ha : 0 ≤ a)
    (x : Cube I) :
    (heat a W x - heat a (rootField W) x ^ 2)^2 ≤
      (2/5)^2 * heat a (fun y => W y^2) x := by
  let V := heat a (fun y => W y^2) x
  have hv : 0 ≤ V := heat_nn ha (fun _ => sq_nonneg _) x
  let s := √(√V/5)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : V = 25 * (s^2)^2 := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.sq_sqrt hv]
  have h (y : Cube I) : (27*s^2)*(W y - 2*s*rootField W y) ≤ W y^2 := by
    have h1 := variance_scalar (rootField W y) s (Real.sqrt_nonneg _) hs
    have h2 : (rootField W y)^2 = W y := Real.sq_sqrt (hw _)
    rw [show (rootField W y)^4 = ((rootField W y)^2)^2 by ring,h2] at h1
    exact h1
  have hb := heat_mono ha h x
  simp only [heat_mul,heat_sub] at hb
  change _ ≤ V at hb
  have h0 : heat a (rootField W) x ^ 2 ≤ heat a W x := by
    have hh := sq_noise (rho_sq ha) (rootField W) x
    have hh' (y) : rootField W y ^2 = W y := Real.sq_sqrt (hw _)
    simp only [hh'] at hh
    exact hh
  have h1 : heat a W x - heat a (rootField W) x ^ 2 ≤ 2*s^2 := by
    by_cases hz : s^2 = 0
    · have h2 : heat a W x ^ 2 ≤ V := sq_noise (rho_sq ha) _ _
      rw [hz] at he ⊢
      nlinarith [sq_nonneg (heat a (rootField W) x)]
    have hp := (sq_nonneg s).lt_of_ne (Ne.symm hz)
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hb,he,mul_nonneg hp.le (sq_nonneg (heat a (rootField W) x - s)),
      sq_nonneg (s^2)]
  change _ ≤ (2/5)^2 * V
  rw [he,show (2/5:ℝ)^2 * (25*(s^2)^2) = (2*s^2)^2 by ring]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h0) h1 _

lemma variance_len {W : Field I} (hw : ∀ x, 0 ≤ W x) {a : ℝ} (ha : 0 ≤ a) :
    len ((Frame.single (rootField W)).tail (rho a) 0) ≤ (2/5)*len W := by
  let F := Frame.single (rootField W)
  have h (x) : F.tail (rho a) 0 x ^ 2 ≤ (2/5)^2 * heat a (fun y => W y^2) x := by
    have he : (F.cut (rho a) 0).mass x = noise (rho a) (rootField W) x ^ 2 := by
      rw [cut_zero]
      change (∑ _ : Unit, noise (rho a) (rootField W) x ^ 2) = _
      simp
    rw [Frame.tail,he,root_mass hw]
    exact variance_point hw ha _
  have hh : square (F.tail (rho a) 0) ≤ (2/5)^2 * square W := by
    refine (expect_le_expect (s := univ) (fun x _ => h x)).trans ?_
    rw [← mul_expect,heat,mean_noise]
    exact le_rfl
  rw [← len_sq,← len_sq,← mul_pow] at hh
  change len (F.tail (rho a) 0) ≤ _
  nlinarith [len_nn W]

end FixedHost.Rank
