module

public import Lemmata.BoundedIndependence.FixedHost.Rank.SmallGap
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open Real (exp log)

namespace Packing

variable {J : Type} [DecidableEq J] [Fintype J]

/-- Permutations carrying the entire source set into the designated cells. -/
def fits (s t : Finset J) : Finset (Equiv.Perm J) :=
  univ.filter (fun π => ∀ j ∈ s, π j ∈ t)

lemma fits_swap {s t : Finset J} {i j : J} (hi : i ∉ s) (hj : j ∉ s) :
    (fits (insert i s) t).card = (fits (insert j s) t).card := by
  let f := fun π : Equiv.Perm J => (Equiv.swap i j).trans π
  have hf : Function.Involutive f := by
    intro π
    ext x
    simp [f]
  apply card_equiv hf.toPerm
  intro π
  have hh (x : J) (hx : x ∈ s) : f π x = π x := by
    simp [f,Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hi) (ne_of_mem_of_not_mem hx hj)]
  have he : f π j = π i := by simp [f]
  change _ ↔ f π ∈ _
  simp only [fits,mem_filter,mem_univ,true_and,forall_mem_insert,he]
  exact and_congr_right fun _ => forall_congr' fun x =>
    forall_congr' fun hx => by rw [hh x hx]

lemma fits_sum (s t : Finset J) :
    (∑ i, (fits (insert i s) t).card) = (fits s t).card * t.card := by
  have hs (i : J) : fits (insert i s) t = (fits s t).filter fun π => π i ∈ t := by
    ext π
    simp [fits,and_comm]
  simp only [hs,card_filter (fun π => π _ ∈ t) (fits s t)]
  rw [sum_comm]
  have hc (π : Equiv.Perm J) :
      (∑ i, if π i ∈ t then (1:ℕ) else 0) = t.card := by
    rw [Equiv.sum_comp π (fun k => if k ∈ t then (1:ℕ) else 0),← card_filter]
    simp
  simp only [hc,sum_const,nsmul_eq_mul,Nat.cast_id]

lemma fits_step (s t : Finset J) {j : J} (hj : j ∉ s) :
    (fits (insert j s) t).card * Fintype.card J ≤ (fits s t).card * t.card := by
  have he : (fits (insert j s) t).card * Fintype.card J =
      ∑ _ : J, (fits (insert j s) t).card := by simp [mul_comm]
  rw [← fits_sum,he]
  refine sum_le_sum ?_
  intro i _
  by_cases hi : i ∈ s
  · rw [insert_eq_of_mem hi]
    refine card_le_card ?_
    intro π hp
    simp only [fits,mem_filter,mem_univ,true_and,forall_mem_insert] at *
    exact hp.2
  · exact (fits_swap hj hi).le

lemma bound (s t : Finset J) :
    (fits s t).card * Fintype.card J ^ s.card ≤
    Fintype.card (Equiv.Perm J) * t.card ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [fits]
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj,pow_succ',pow_succ,← mul_assoc,← mul_assoc]
    refine (Nat.mul_le_mul_right _ (fits_step s t hj)).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ih

end Packing

end FixedHost.Rank
