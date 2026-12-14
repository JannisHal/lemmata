module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Neighbors

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Separate price per endpoint for the ordinary comparison. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {q : ℕ} {f : Finset V → ℝ} {τ u θ : ℝ} {L : Family V}

lemma partners_kids (G : Finset V) (x : V) (hq : 0 < q) (hf : ∀ X, 0 ≤ f X)
    (hf' : ∀ X, f X ≤ 1) (hτ : (2:ℝ)^d * (1/4)^q ≤ τ) :
    (partners G (kids G f d τ 1 u {x}) x).card * base q ≤ 2*(16*(1000*u)^2) := by
  have hp := base_pos hq
  have he := sum_le_sum (s := ({x} : Finset V).powerset) (fun Y _ =>
    bill_extend (G := G) (m := u) {x} hq zero_lt_one (masked_nn {x} Y hf)
      (masked_le {x} Y hf') hτ)
  have hi := (partners_bill G x hp (kids G f d τ 1 u {x})).trans
    ((bill_bi _ _ hp.le).trans he)
  rw [sum_const,nsmul_eq_mul,card_powerset,card_singleton,pow_one,pow_one,
    Nat.cast_ofNat,mul_one] at hi
  unfold base at *
  apply le_of_mul_le_mul_right _ hp
  linarith

theorem partners_extra (G : Finset V) (x : V) (hq : 0 < q) (hu : 1 ≤ u)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1) (hτ : (2:ℝ)^d * (1/4)^q ≤ τ) :
    (partners G (extra G f d τ 1 u) x).card * base q ≤ 2*price u := by
  let A := firstPairs G f d τ u x
  let C := G.filter fun y => {y} ∈ strong G f d τ
  let E := partners G (kids G f d τ 1 u {x}) x
  have hsub : partners G (extra G f d τ 1 u) x ⊆ A ∪ C ∪ E := by
    intro y hy
    obtain ⟨hy',hne,hh⟩ := mem_filter.mp hy
    rcases pair_origin hu hh with hm | hm | hm
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy',hne,hm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy',hm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hy',hne,hm⟩)
  have hcnt := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A C) _))
  have hp := base_pos hq
  have hb : (C.card:ℝ) * base q ≤ price u :=
    (single_bill G hp (strong G f d τ)).trans ((bill_mono hp.le strong_sub).trans
      (extra_bill G u hq zero_lt_one le_rfl hf hf' hτ))
  have ha : (A.card:ℝ) * base q ≤ 16*(1000*u)^2 := direct_bound G x hq hf hf' hτ
  have he : (E.card:ℝ) * base q ≤ 2*(16*(1000*u)^2) := partners_kids G x hq hf hf' hτ
  have htot := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) hp.le
  push_cast at htot
  have hu' : 3*(16*(1000*u)^2) ≤ price u := by
    unfold price rate
    nlinarith [sq_nonneg u]
  linarith

lemma partners_union (F : Finset V) (x : V) (L M : Family V) :
    ((partners F (L ∪ M) x).card:ℝ) ≤ (partners F L x).card + (partners F M x).card := by
  have h : partners F (L ∪ M) x = partners F L x ∪ partners F M x := by
    ext y
    simp only [partners,mem_filter,mem_union]
    tauto
  rw [h]
  exact_mod_cast card_union_le _ _

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
