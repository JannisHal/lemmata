module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Disk
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset Metric
namespace Fourth

open scoped InnerProductSpace symmDiff

variable {I E : Type} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def power (P : Space I E) : Field I := fun x => ‖P x‖^2

lemma power_expansion {d : ℕ} (a : ↥(low I d) → E) (x : Cube I) :
    ‖∑ S : ↥(low I d), (chi S.val x:ℂ) • a S‖ ^ 2 =
    ∑ S, ∑ T, (⟪a S, a T⟫_ℂ).re * chi (S.val ∆ T.val) x := by
  have hh (v : E) : ‖v‖^2 = (⟪v,v⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖v‖^2 = (((‖v‖:ℝ):ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [hh,sum_inner]
  simp only [inner_sum]
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  rw [← chi_diff]
  ring

lemma high_coeff {d : ℕ} {R : Finset I} (hr : 2*d < R.card) (a : ↥(low I d) → E) :
    coeff id (fun x => ‖∑ S : ↥(low I d), (chi S.val x:ℂ) • a S‖ ^ 2) R = 0 := by
  have he (S T : ↥(low I d)) : coeff id (chi (S.val ∆ T.val)) R = 0 := by
    have hs := (mem_low d S.val).mp S.prop
    have ht := (mem_low d T.val).mp T.prop
    have hh := card_diff S.val T.val
    have hn : S.val ∆ T.val ≠ R := fun h => by rw [h] at hh; omega
    exact ((cube_uniform ((S.val ∆ T.val).card + R.card)).orth _ _ le_rfl).trans (ite_eq_right hn)
  simp only [power_expansion,coeff_sum,coeff_mul,he,mul_zero,sum_const_zero]

lemma power_poly {d : ℕ} {P : Space I E} (a : ↥(low I d) → E)
    (hp : ∀ x, P x = ∑ S, (chi S.val x : ℂ) • a S) (D : ℕ) (hd : 2*d ≤ D) :
    poly D (coeff id (power P)) = power P := by
  funext x
  rw [poly,← expansion (power P) x]
  refine sum_subset (subset_univ _) ?_
  intro R _ hr
  have hh : 2*d < R.card := lt_of_le_of_lt hd (lt_of_not_ge (mt (mem_low _ _).mpr hr))
  have he : power P = fun y => ‖∑ S, (chi S.val y : ℂ) • a S‖ ^ 2 := by
    funext y
    rw [power,hp]
  rw [he,high_coeff hh,zero_mul]

lemma fourth_approx [FiniteDimensional ℂ E] (c : Finset I → E) (d D : ℕ) (hd : 2*d ≤ D)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ P : Space I E, poly D (coeff id (power P)) = power P ∧
      ‖output c (s:ℂ) - P‖ ≤ 2*(1-gain s)^(d+1)*‖output c 1‖ := by
  let v : ↥(low I d) → Space I E := fun i => wave c i.val
  let S := Submodule.span ℂ (Set.range v)
  have hv : ∀ i : Finset I, i.card ≤ d → wave c i ∈ S :=
    fun i hi => Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,(mem_low d i).mpr hi⟩,rfl⟩)
  obtain ⟨P,hP,hE⟩ := approximate (wave c) Finset.card d S hv (norm_nonneg (output c 1))
    (fun z hz => contract c hz) hs hs'
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := v)).mp hP
  refine ⟨P,power_poly (fun i => r i • c i.val) ?_ D hd,hE⟩
  intro x
  rw [← hr]
  simp only [v,wave,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

end Fourth
end FixedHost.Rank
