module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Greedy
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Drop all caps of at least half the rank. The separation inequality
permits at most one smaller cap. For each set W a fractional point
of the resulting polytope has at most twice the mass of a largest
independent subset of W.
-/
namespace Rules
variable {E X : Type} [DecidableEq E] (G : Rules E X)

structure Keep (G : Rules E X) where
  S : Finset E
  b : ℕ
  ok : ∀ B, G.Base B → (B ∩ S).card ≤ b
  covers : ∀ i, G.rank ≤ 2*G.cap i ∨ (G.flat i = S ∧ G.cap i = b)

def keep : G.Keep := by
  classical
  by_cases h : ∃ i, 2*G.cap i < G.rank
  · let i := h.choose
    refine ⟨G.flat i,G.cap i,fun _ hb => hb.2 i,?_⟩
    intro j
    by_cases he : j = i
    · exact .inr ⟨by rw [he],by rw [he]⟩
    · have h1 := G.separate j i he
      have h2 : 2*G.cap i < G.rank := h.choose_spec
      exact .inl (by omega)
  · exact ⟨∅,0,by simp,fun i => .inl (not_lt.mp (fun he => h ⟨i,he⟩))⟩

namespace Keep
variable {G} (K : G.Keep)

lemma half {I : Finset E} (hs : I.card ≤ G.rank) (hh : 2*I.card ≤ G.rank+1)
    (hi : (I ∩ K.S).card ≤ K.b) : G.Indep I := by
  refine ⟨hs,?_⟩
  intro i
  rcases K.covers i with h|⟨he,hc⟩
  · exact (card_le_card inter_subset_left).trans (by omega)
  · rw [he,hc]
    exact hi

variable [Fintype E]

structure Relax (p : E → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  box : ∀ i, p i ≤ 1
  total : ∑ i, p i ≤ G.rank
  special : ∑ i ∈ K.S, p i ≤ K.b

variable {K} {p : E → ℝ} (h : K.Relax p)
include h

lemma mass (S : Finset E) : ∑ i ∈ S, p i ≤ (S.card:ℝ) := by
  simpa using sum_le_card_nsmul S p (1:ℝ) (fun i _ => h.box i)

lemma maximize (W : Finset E) :
    ∃ T ⊆ W, (T ∩ K.S).card ≤ K.b ∧ ∑ i ∈ W, p i ≤ (T.card:ℝ) := by
  let c := min (W ∩ K.S).card K.b
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (min_le_left (W ∩ K.S).card K.b)
  refine ⟨(W \ K.S) ∪ U,union_subset sdiff_subset (hu.trans inter_subset_left),?_,?_⟩
  · refine (card_le_card (t := U) ?_).trans (hc.le.trans (min_le_right _ _))
    intro i hi
    obtain ⟨hi,hs⟩ := mem_inter.mp hi
    exact (mem_union.mp hi).resolve_left (fun hm => (mem_sdiff.mp hm).2 hs)
  · have hh : ∑ i ∈ W ∩ K.S, p i ≤ (c:ℝ) := by
      rw [show (c:ℝ) = _ from Nat.cast_min _ _]
      exact le_min (mass h _) ((sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun i _ _ => h.nn i)).trans h.special)
    have hd : Disjoint (W \ K.S) U := (disjoint_sdiff_inter W K.S).mono_right hu
    rw [card_union_of_disjoint hd,hc,Nat.cast_add,← sum_inter_add_sum_sdiff W K.S,
      add_comm]
    exact add_le_add (mass h _) hh

theorem twice {W B : Finset E} (hb : G.Best W B) :
    ∑ i ∈ W, p i ≤ 2*((W ∩ B).card:ℝ) := by
  obtain ⟨T,ht,hT,hm⟩ := maximize h W
  let j := min T.card G.rank
  have hh : ∑ i ∈ W, p i ≤ (j:ℝ) := by
    unfold j
    rw [Nat.cast_min]
    exact le_min hm ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => h.nn i)).trans h.total)
  have hj : j ≤ G.rank := min_le_right _ _
  have ht' : j ≤ T.card := min_le_left _ _
  obtain ⟨I,hi,he⟩ := exists_subset_card_eq (show (j+1)/2 ≤ T.card by omega)
  have hI := K.half (I := I) (by omega) (by omega)
    ((card_le_card (inter_subset_inter hi (Subset.refl _))).trans hT)
  have := hb _ hI (hi.trans ht)
  exact hh.trans (by exact_mod_cast (show j ≤ 2*(W ∩ B).card by omega))

end Keep
end Rules

end FixedHost.Rank.SplitMatroid
