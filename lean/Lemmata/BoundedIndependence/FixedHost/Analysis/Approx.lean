module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Columns
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

open Split Improve

/-!
The scalar estimate used by the rank argument. All constants are independent
of both the dimension and the input field. No lower bound on the measure
of a nonzero set is required.
-/

def speed (t : ℝ) := gain (rho (t/16)) / (4*(2*big+1))

lemma speed_pos {t : ℝ} (ht : 0 < t) : 0 < speed t := by
  have hh : rho (t/16) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have := big_pos
  unfold speed
  exact div_pos (gain_pos (rho_pos _) hh) (by positivity)

lemma span_exists (x : ℝ) (hx : 1 ≤ x) : ∃ j, span j ≤ x ∧ x < 2*span j := by
  classical
  have h : ∃ i, x < span i := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
    exact ⟨i,hi⟩
  have hs := Nat.find_spec h
  have hp : Nat.find h ≠ 0 := by
    intro hz
    rw [hz,show span 0 = 1 by rfl] at hs
    linarith
  refine ⟨Nat.find h - 1,le_of_not_gt (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)),?_⟩
  rw [mul_comm,← span_step,Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  exact hs

lemma rate_bounds {j D : ℕ} {u : ℝ} (hu : 0 < u)
    (h : span j ≤ 2*(speed u*D)) :
    (2*big+1)*span j ≤ ((D/2:ℕ)+1:ℝ)*gain (rho (u/16)) := by
  have hb : 0 < 2*big+1 := by linarith [big_pos]
  have h1 : (2*big+1)*span j ≤ (D:ℝ)/2*gain (rho (u/16)) := by
    refine (mul_le_mul_of_nonneg_left h hb.le).trans (le_of_eq ?_)
    unfold speed
    field_simp
    ring
  have h2 : (D:ℝ) ≤ 2*((D/2:ℕ)+1:ℝ) := by exact_mod_cast (show D ≤ 2*(D/2+1) by omega)
  have hs : rho (u/16) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (gain_pos (rho_pos _) hs).le)

lemma decay_fourth {j d : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (h : (2*big+1)*span j ≤ ((d:ℝ)+1)*gain a) :
    (1-gain a)^(d+1)*exp (2*big*span j) ≤ exp (-span j) := by
  have hb : 0 ≤ 1-gain a := (sub_pos.mpr (gain_lt ha ha')).le
  have he : 1-gain a ≤ exp (-(gain a)) := by
    linarith [Real.add_one_le_exp (-(gain a))]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb he (d+1)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

lemma approx_large {u : ℝ} (hu : 0 < u) (D : ℕ)
    (hp : 1 ≤ 2*(speed u*D)) (W : Field I) (hw : ∀ x, 0 ≤ W x) :
    ∃ a : Finset I → ℝ, (∀ x, 0 ≤ poly D a x) ∧
      len (fun x => heat u W x - poly D a x) ≤ 9 * exp (-(speed u*D)) * len W := by
  obtain ⟨j,hj,hj'⟩ := span_exists _ hp
  obtain ⟨H,hH,_,hF⟩ := smooth_factor hu j W hw
  obtain ⟨a,ha,he⟩ := Fourth.fourth_frame H (D/2) D (by omega) (by linarith : 0 < u/16)
  refine ⟨a,ha,?_⟩
  let G := (H.smoothed (u/16)).mass
  have hh : len (fun x => G x - poly D a x) ≤ 8*exp (-span j)*len W := by
    have ha' : rho (u/16) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpos : 0 ≤ 1-gain (rho (u/16)) := (sub_pos.mpr (gain_lt (rho_pos _) ha')).le
    refine (he.trans (mul_le_mul_of_nonneg_left hH (by positivity))).trans ?_
    rw [← mul_assoc, mul_assoc (8:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (decay_fourth (rho_pos _) ha' (rate_bounds hu hj)) (by norm_num)) (len_nn W)
  have hs := (len_add (fun x => heat u W x - G x) (fun x => G x - poly D a x)).trans
    (add_le_add hF hh)
  have hid (x) : heat u W x - G x + (G x - poly D a x) = heat u W x - poly D a x := by ring
  simp only [hid] at hs
  refine hs.trans ?_
  have h1 : exp (-span j) ≤ exp (-(speed u*D)) := Real.exp_le_exp.mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right h1 (len_nn W)]

lemma approx_full {u : ℝ} (hu : 0 < u) (D : ℕ) (W : Field I) (hw : ∀ x, 0 ≤ W x) :
    ∃ a : Finset I → ℝ, (∀ x, 0 ≤ poly D a x) ∧
      len (fun x => heat u W x - poly D a x) ≤ 9 * exp (-(speed u*D)) * len W := by
  by_cases hp : 1 ≤ 2*(speed u*D)
  · exact approx_large hu D hp W hw
  have hh : poly D (fun _ : Finset I => 0) = fun _ => 0 := by funext x; simp [poly]
  refine ⟨fun _ => 0,by rw [hh]; exact fun _ => le_rfl,?_⟩
  simp only [hh,sub_zero]
  exact (len_heat hu.le W).trans (le_mul_of_one_le_left (len_nn W)
    (by linarith [Real.add_one_le_exp (-(speed u*D))]))

theorem positive_approx {u : ℝ} (hu : 0 < u) (D : ℕ) :
    PositiveApprox I D (rho u) (9 * exp (-(speed u*D))) := by
  apply of_full_approx
  intro W hw
  obtain ⟨a,ha,he⟩ := approx_full hu D W hw
  refine ⟨a,ha,?_⟩
  have hh := pow_le_pow_left₀ (len_nn _) he 2
  rw [len_sq,mul_pow,len_sq] at hh
  exact hh

end FixedHost.Rank
