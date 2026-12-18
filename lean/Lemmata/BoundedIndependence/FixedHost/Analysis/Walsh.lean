module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Compression
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

lemma all_low : low I (Fintype.card I) = univ := eq_univ_iff_forall.mpr fun _ => low_of_mem

lemma char_delta (x y : Cube I) :
    (∑ S : Finset I, chi S x * chi S y) =
      if x = y then (Fintype.card (Cube I) : ℝ) else 0 := by
  by_cases h : x = y
  · subst y
    simp [Cube]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hh : (univ : Finset I).powerset = univ :=
    eq_univ_iff_forall.mpr fun s => mem_powerset.mpr (subset_univ _)
  have he := prod_one_add (f := fun i => sign (x i)*sign (y i)) univ
  rw [hh] at he
  simp only [prod_mul_distrib] at he
  unfold chi
  rw [← he]
  apply prod_eq_zero (mem_univ i)
  cases hx : x i <;> cases hy : y i <;> simp_all [sign]

lemma expansion (f : Cube I → ℝ) (x : Cube I) :
    (∑ S, coeff id f S * chi S x) = f x := by
  simp only [coeff,dot,id_eq,expect_mul,← expect_sum_comm]
  rw [Fintype.expect_eq_sum_div_card]
  have hc : (Fintype.card (Cube I) : ℝ) ≠ 0 := by positivity
  simp only [mul_assoc,← mul_sum,char_delta,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  exact mul_div_cancel_right₀ _ hc

abbrev Field (I : Type) := Cube I → ℝ
def partialNoise (s : ℝ) (U : Finset I) (f : Field I) (x : Cube I) :=
  ∑ S : Finset I, coeff id f S *
    (if U ⊆ S then s^(S \ U).card * chi (S \ U) x else 0)

lemma partial_empty (s : ℝ) (f : Field I) : partialNoise s ∅ f = noise s f := by
  funext x
  simp only [partialNoise,empty_subset,ite_true,sdiff_empty,noise,poly,all_low,damp]
  exact sum_congr rfl fun _ _ => by ring

lemma partial_char (s : ℝ) (U S : Finset I) (x : Cube I) :
    partialNoise s U (chi S) x =
      if U ⊆ S then s^(S \ U).card * chi (S \ U) x else 0 := by
  have hh (T : Finset I) : coeff id (chi S) T = if S = T then 1 else 0 :=
    (cube_uniform (S.card+T.card)).orth S T le_rfl
  simp only [partialNoise,hh,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

lemma coeff_mul (f : Field I) (r : ℝ) (S : Finset I) :
    coeff id (fun x => r*f x) S = r * coeff id f S := by
  simp only [coeff,dot,mul_assoc,mul_expect]

lemma coeff_add (f g : Field I) (S : Finset I) :
    coeff id (fun x => f x + g x) S = coeff id f S + coeff id g S := by
  simp only [coeff,dot,add_mul,expect_add_distrib]

lemma coeff_sum {J : Type} (R : Finset J) (f : J → Field I) (S : Finset I) :
    coeff id (fun x => ∑ j ∈ R, f j x) S = ∑ j ∈ R, coeff id (f j) S := by
  simp only [coeff,dot,sum_mul,expect_sum_comm]

lemma partial_mul (s : ℝ) (U : Finset I) (f : Field I) (r : ℝ) :
    partialNoise s U (fun x => r*f x) = fun x => r * partialNoise s U f x := by
  funext x
  simp only [partialNoise,coeff_mul,mul_sum,mul_assoc]

lemma partial_sub (s : ℝ) (U : Finset I) (f g : Field I) :
    partialNoise s U (fun x => f x - g x) =
      fun x => partialNoise s U f x - partialNoise s U g x := by
  funext x
  simp only [partialNoise,coeff,dot,sub_mul,expect_sub_distrib,sum_sub_distrib]

lemma partial_sum {J : Type} (s : ℝ) (U : Finset I) (R : Finset J) (f : J → Field I) :
    partialNoise s U (fun x => ∑ j ∈ R, f j x) =
      fun x => ∑ j ∈ R, partialNoise s U (f j) x := by
  funext x
  simp only [partialNoise,coeff_sum,sum_mul]
  rw [sum_comm]

@[simp] lemma noise_one (f : Field I) : noise 1 f = f := by
  funext x
  simp only [noise,poly,damp,one_pow,one_mul,all_low,expansion]

lemma noise_comp (s t : ℝ) (f : Field I) : noise s (noise t f) = noise (s*t) f := by
  have hh (S : Finset I) : coeff id (noise t f) S = damp t (coeff id f) S :=
    (cube_uniform (2 * Fintype.card I)).coeff_poly le_rfl _ low_of_mem
  funext x
  change poly _ (damp s (coeff id (noise t f))) x = _
  rw [funext hh]
  simp only [noise,poly,damp,mul_pow,mul_assoc]

lemma noise_mul (s r : ℝ) (f : Field I) :
    noise s (fun x => r*f x) = fun x => r * noise s f x := by
  simp only [← partial_empty,partial_mul]

lemma noise_add (s : ℝ) (f g : Field I) :
    noise s (fun x => f x + g x) = fun x => noise s f x + noise s g x := by
  funext x
  simp only [noise,poly,damp,coeff_add,mul_add,add_mul,sum_add_distrib]

lemma noise_sub (s : ℝ) (f g : Field I) :
    noise s (fun x => f x - g x) = fun x => noise s f x - noise s g x := by
  simp only [← partial_empty,partial_sub]

lemma noise_sum {J : Type} (s : ℝ) (R : Finset J) (f : J → Field I) :
    noise s (fun x => ∑ j ∈ R, f j x) = fun x => ∑ j ∈ R, noise s (f j) x := by
  simp only [← partial_empty,partial_sum]

end FixedHost.Rank
