module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Lens
public import Lemmata.BoundedIndependence.FixedHost.Analysis.Walsh
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
variable {I E : Type} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Fourth

/-!
Fourier multiplication by a complex scalar on one coordinate, then all
coordinates. Pair opposite endpoints of each edge in the fourth-power sum.
-/

def flip (i : I) (x : Cube I) : Cube I := fun j => if j = i then !(x j) else x j

omit [Fintype I] in
lemma flip_twice (i : I) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flip,h]

omit [Fintype I] in
lemma chi_flip (i : I) (S : Finset I) (x : Cube I) :
    chi S (flip i x) = if i ∈ S then -chi S x else chi S x := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    unfold chi
    rw [← mul_prod_erase _ (fun j => sign (flip i x j)) hi,
      ← mul_prod_erase _ (fun j => sign (x j)) hi]
    have he : (∏ j ∈ S.erase i, sign (flip i x j)) = ∏ j ∈ S.erase i, sign (x j) :=
      prod_congr rfl fun j hj => by simp [flip,(mem_erase.mp hj).1]
    rw [he]
    cases hx : x i <;> simp [flip,hx,sign]
  · rw [ite_eq_right hi]
    exact prod_congr rfl fun j hj => by
      have h : j ≠ i := ne_of_mem_of_not_mem hj hi
      simp [flip,h]

def term (c : Finset I → E) (z : ℂ) (A S : Finset I) (x : Cube I) :=
  (z^(S∩A).card * (chi S x : ℂ)) • c S

def field (c : Finset I → E) (z : ℂ) (A : Finset I) (x : Cube I) :=
  ∑ S, term c z A S x

lemma split_one (c : Finset I → E) (z : ℂ) (A : Finset I)
    {i : I} (hi : i ∉ A) (x : Cube I) :
    ∃ v w : E, field c z A x = v+w ∧ field c z A (flip i x) = v-w ∧
      field c z (insert i A) x = v+z • w ∧
      field c z (insert i A) (flip i x) = v-z • w := by
  let v := ∑ S : Finset I, if i ∈ S then (0:E) else term c z A S x
  let w := ∑ S : Finset I, if i ∈ S then term c z A S x else (0:E)
  have he (S : Finset I) (h : i ∈ S) :
      (S∩insert i A).card = (S∩A).card + 1 := by
    have hh : S ∩ insert i A = insert i (S∩A) := by
      ext j
      simp only [mem_insert,mem_inter]
      by_cases hj : j = i <;> simp [hj,h]
    rw [hh,card_insert_of_notMem (by simp [hi])]
  have he' (S : Finset I) (h : i ∉ S) : S ∩ insert i A = S∩A := by
    ext j
    by_cases hj : j = i <;> simp [hj,h]
  refine ⟨v,w,?_,?_,?_,?_⟩ <;> unfold v w field <;>
    simp only [Finset.smul_sum,← sum_add_distrib,← sum_sub_distrib] <;>
    refine sum_congr rfl fun S _ => ?_ <;> by_cases hs : i ∈ S
  all_goals
    simp only [term]
    try rw [he S hs]
    try rw [he' S hs]
    simp_all only [chi_flip,ite_true,ite_false,pow_succ',mul_assoc,smul_smul,
      Complex.ofReal_neg,mul_neg,neg_smul,add_zero,zero_add,sub_zero,zero_sub,smul_zero]

lemma field_contract (c : Finset I → E) {z : ℂ} (hz : Lens z) (A : Finset I) :
    (∑ x, ‖field c z A x‖^4) ≤ ∑ x, ‖field c z ∅ x‖^4 := by
  induction A using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i A hi ih =>
    have hh (x : Cube I) :
        ‖field c z (insert i A) x‖^4 + ‖field c z (insert i A) (flip i x)‖^4 ≤
        ‖field c z A x‖^4 + ‖field c z A (flip i x)‖^4 := by
      obtain ⟨v,w,h1,h2,h3,h4⟩ := split_one c z A hi x
      rw [h1,h2,h3,h4]
      exact lens_contract hz v w
    have he (s : Finset I) :
        (∑ x, ‖field c z s (flip i x)‖^4) = ∑ x, ‖field c z s x‖^4 :=
      Equiv.sum_comp (flip_twice i).toPerm (fun x => ‖field c z s x‖^4)
    have h := sum_le_sum (s := univ) (fun x _ => hh x)
    rw [sum_add_distrib,sum_add_distrib,he,he] at h
    linarith

scoped instance : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

abbrev Space (I E : Type) := PiLp 4 (fun _ : Cube I => E)

def wave (c : Finset I → E) (S : Finset I) : Space I E :=
  WithLp.toLp 4 (fun x => (chi S x : ℂ) • c S)

def output (c : Finset I → E) (z : ℂ) : Space I E :=
  ∑ S, z^S.card • wave c S

omit [InnerProductSpace ℂ E] in
lemma pow_four (f : Space I E) : ‖f‖^4 = ∑ x, ‖f x‖^4 := by
  rw [PiLp.norm_eq_of_nat 4 (by norm_num) f,one_div,
    Real.rpow_inv_natCast_pow (sum_nonneg fun _ _ => by positivity) (by decide : 4 ≠ 0)]

omit [DecidableEq I] in
lemma output_apply (c : Finset I → E) (z : ℂ) (x : Cube I) :
    output c z x = ∑ S, (z^S.card * (chi S x:ℂ)) • c S := by
  simp only [output,wave,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_smul]

lemma contract (c : Finset I → E) {z : ℂ} (hz : Lens z) :
    ‖output c z‖ ≤ ‖output c 1‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 4 ≠ 0)).mp
  rw [pow_four,pow_four]
  have h := field_contract c hz univ
  simpa only [output_apply,field,term,inter_univ,inter_empty,card_empty,pow_zero,one_pow] using h

end Fourth
end FixedHost.Rank
