module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Energy

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Each two-element entry is created from the empty start, from its
fixed endpoint, or from a strong singleton at the other endpoint. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {f : Finset V → ℝ} {τ u v : ℝ} {D J X : Finset V}

def Comes (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ u : ℝ)
    (X : Finset V) :=
  ∃ D ∈ strong G f d τ, ∃ Y ⊆ D, ∃ J ⊆ G \ D, J ≠ ∅ ∧ D ∪ J = X ∧
    τ < (2:ℝ)^d * mean G (masked D Y f) ∧
    mean G (masked D Y f) < 1000*u * |fourier G (masked D Y f) J|

lemma comes_kid (hd : D ∈ strong G f d τ) (hu : v ≤ u)
    (h : X ∈ kids G f d τ 1 v D) : Comes G f d τ u X := by
  obtain ⟨Y,hY,he⟩ := mem_biUnion.mp h
  rw [extend] at he
  split at he
  next hy =>
    obtain ⟨J,hj,hx⟩ := mem_biUnion.mp he
    obtain ⟨hh,hne,hm⟩ := mem_filter.mp hj
    refine ⟨D,hd,Y,mem_powerset.mp hY,J,mem_powerset.mp hh,hne,(mem_singleton.mp hx).symm,hy,?_⟩
    simp only [one_pow,mul_one] at hm
    exact hm.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num)) (abs_nonneg _))
  next => simp at he

lemma comes_grow {A : Family V} {b : ℕ}
    (ha : A ⊆ strong G f d τ) (hu : v ≤ u)
    (h : X ∈ grow G f d τ 1 v b A) :
    X ∈ A ∨ Comes G f d τ u X := by
  rcases mem_union.mp h with hm | hm
  · exact .inl hm
  obtain ⟨D,hd,hk⟩ := mem_biUnion.mp hm
  exact .inr (comes_kid (ha (mem_filter.mp hd).1) hu hk)

lemma comes_extra (hu : 1 ≤ u) (hne : X ≠ ∅)
    (h : X ∈ extra G f d τ 1 u) : Comes G f d τ u X := by
  have h₃ : early G f d τ 1 1 ⊆ strong G f d τ := old
  have h₂ := (show grow G f d τ 1 1 0 {∅} ⊆ early G f d τ 1 1 from old).trans h₃
  have h₁ := (show ({∅} : Family V) ⊆ grow G f d τ 1 1 0 {∅} from old).trans h₂
  rcases mem_union.mp h with hm | hm
  · rcases comes_grow h₃ (by simpa using hu : (1:ℝ)^2 ≤ u) hm with hh | hh
    · rcases comes_grow h₂ hu hh with hx | hx
      · rcases comes_grow h₁ hu hx with he | he
        · exact (hne (mem_singleton.mp he)).elim
        · exact he
      · exact hx
    · exact hh
  · obtain ⟨D,hd,hk⟩ := mem_biUnion.mp hm
    exact comes_kid (mem_filter.mp hd).1 (by simp) hk

def direct (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ u : ℝ)
    (X : Finset V) :=
  τ < (2:ℝ)^d * mean G f ∧ mean G f < 1000*u * |fourier G f X|

lemma pair_origin {x y : V} (hu : 1 ≤ u) (h : {x,y} ∈ extra G f d τ 1 u) :
    direct G f d τ u {x,y} ∨ {y} ∈ strong G f d τ ∨
      {x,y} ∈ kids G f d τ 1 u {x} := by
  obtain ⟨D,hd,Y,_,J,hj,hne,he,ht,hb⟩ := comes_extra hu (by simp) h
  have hds : D ⊆ {x,y} := he ▸ (show D ⊆ D ∪ J from subset_union_left)
  have hdj := (subset_sdiff.mp hj).2.symm
  have hs : D.card ≤ 1 := by
    have hc : (D ∪ J).card ≤ 2 := by rw [he]; simpa using card_insert_le x ({y} : Finset V)
    rw [card_union_of_disjoint hdj] at hc
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    omega
  by_cases hD : D = ∅
  · subst D
    have hme : masked ∅ Y f = f := by funext X; simp [masked]
    rw [hme] at ht hb
    rw [empty_union] at he
    exact .inl ⟨ht,he ▸ hb⟩
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hD
  have hz' : D = {z} := by
    ext v
    exact ⟨fun hv => mem_singleton.mpr (card_le_one.mp hs _ hv _ hz),
      fun hm => by rw [mem_singleton.mp hm]; exact hz⟩
  have hm := hds hz
  rcases mem_insert.mp hm with hh | hh
  · subst z
    right
    right
    rw [← he,← hz']
    have hh := add_child (u := u) zero_lt_one hj hne ht (by simpa using hb)
    simpa using hh
  · rw [mem_singleton.mp hh] at hz'
    exact .inr (.inl (hz' ▸ hd))

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
