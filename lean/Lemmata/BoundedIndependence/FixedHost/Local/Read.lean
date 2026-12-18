module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Linked
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Local
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Read a table one column at a time. When the dependence of a column
on the row input has degree at most d, the signed test equals a
genuine noise average. The columns can be chosen independently.
-/

variable {I X Y : Type} [DecidableEq I] [Fintype I] {d t k : ℕ}

def Reads {A : Type} (U : Finset I) (f : Cube I → A) : Prop :=
  ∀ x y, (∀ i ∈ U, x i = y i) → f x = f y

def Degree (d : ℕ) (f : Field I) : Prop :=
  ∀ S : Finset I, d < S.card → coeff id f S = 0

variable {U : Finset I} {f g : Field I}

lemma Reads.degree (hf : Reads U f) (hU : U.card ≤ d) : Degree d f := by
  intro S hs
  obtain ⟨i,hi,hu⟩ := not_subset.mp (show ¬S ⊆ U from
    fun h => (not_le_of_gt hs) ((card_le_card h).trans hU))
  have he (x : Cube I) : f (Fourth.flip i x) = f x :=
    hf _ _ fun j hj => by simp [Fourth.flip,ne_of_mem_of_not_mem hj hu]
  have h := Fintype.expect_equiv (Fourth.flip_twice i).toPerm
    (fun x => -(f x * chi S x)) (fun x => f x * chi S x)
    (fun x => by
      change -(f x * chi S x) = f (Fourth.flip i x) * chi S (Fourth.flip i x)
      rw [he,Fourth.chi_flip,ite_eq_left hi,mul_neg])
  rw [expect_neg_distrib] at h
  unfold coeff dot
  simp only [id_eq]
  linarith

lemma Degree.sub (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun x => f x - g x) := by
  intro S hs
  have he : coeff id (fun x => f x - g x) S = coeff id f S - coeff id g S := by
    simp only [coeff,dot,sub_mul,expect_sub_distrib]
  rw [he,hf S hs,hg S hs,sub_zero]

lemma Degree.smul (hf : Degree d f) (c : ℝ) :
    Degree d (fun x => c * f x) := by
  intro S hs
  rw [coeff_mul,hf S hs,mul_zero]

lemma degree_const (c : ℝ) : Degree d (fun _ : Cube I => c) :=
  Reads.degree (U := ∅) (fun _ _ _ => rfl) (by simp)

lemma degree_sum {J : Type} (T : Finset J) (F : J → Field I)
    (h : ∀ j ∈ T, Degree d (F j)) :
    Degree d (fun x => ∑ j ∈ T, F j x) := by
  intro S hs
  rw [coeff_sum]
  exact sum_eq_zero fun j hj => h j hj S hs

lemma Degree.poly_eq (hf : Degree d f) : poly d (coeff id f) = f := by
  funext x
  rw [poly,← expansion f x]
  exact sum_subset (subset_univ _) fun S _ h =>
    by rw [hf S (lt_of_not_ge (mt (mem_low _ _).mpr h)),zero_mul]

lemma Degree.noise_eq (hf : Degree d f) (a : ℝ) (x : Cube I) :
    noise a f x = ∑ S ∈ low I d, a^S.card * coeff id f S * chi S x := by
  rw [noise,poly,all_low]
  symm
  unfold damp
  exact sum_subset (subset_univ _) fun S _ h =>
    by rw [hf S (lt_of_not_ge (mt (mem_low _ _).mpr h)),mul_zero,zero_mul]

variable [Fintype X] [Fintype Y] [Nonempty X] {φ : X → Cube I} {ψ : Y → Cube I}

lemma Degree.recover (hf : Degree d f) (hφ : UniformTo φ t)
    (hd : 2*d ≤ t) {S : Finset I} (hS : S ∈ low I d) :
    coeff φ (fun x => f (φ x)) S = coeff id f S := by
  have h := hφ.coeff_poly hd (coeff id f) hS
  rwa [hf.poly_eq] at h

theorem signed_read (hφ : UniformTo φ t) (hd : 2*d ≤ t)
    (F : Y → Field I) (h : ∀ y, Degree d (F y)) (s : ℝ) :
    signed φ ψ d s (fun x y => F y (φ x)) =
      𝔼 y, noise (s^2) (F y) (ψ y) := by
  simp only [signed,fun y => (h y).noise_eq (s^2) (ψ y),expect_sum_comm]
  refine sum_congr rfl ?_
  intro S hS
  rw [expect_comm,mul_expect]
  refine expect_congr rfl ?_
  intro y _
  rw [← expect_mul]
  change (s^S.card)^2 * (coeff φ (fun x => F y (φ x)) S * chi S (ψ y)) = _
  rw [(h y).recover hφ hd hS,← pow_mul,← pow_mul,mul_comm S.card,mul_assoc]

end FixedHost.Rank.Local
