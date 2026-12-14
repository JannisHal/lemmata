module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.High

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Monotonicity in both thresholds of the list construction. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {τ σ w u v : ℝ} {f : Finset V → ℝ} {D : Finset V} {A A' : Family V}

lemma kids_subset (h : τ ≤ σ) (hw : 0 < w) (hu : u ≤ v) :
    kids G f d σ w u D ⊆ kids G f d τ w v D := by
  intro X hx
  obtain ⟨Y,hy,he⟩ := mem_biUnion.mp hx
  refine mem_biUnion.mpr ⟨Y,hy,?_⟩
  unfold extend at he ⊢
  split at he
  next hσ =>
    rw [ite_eq_left (h.trans_lt hσ)]
    obtain ⟨J,hj,hx⟩ := mem_biUnion.mp he
    refine mem_biUnion.mpr ⟨J,?_,hx⟩
    obtain ⟨hh,hn,hb⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hh,hn,hb.trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by norm_num)) hw.le) (abs_nonneg _))⟩
  next => simp at he

lemma grow_subset (h : τ ≤ σ) (ha : A ⊆ A') :
    grow G f d σ 1 u m A ⊆ grow G f d τ 1 u m A' := by
  intro X hx
  rcases mem_union.mp hx with he | he
  · exact mem_union_left _ (ha he)
  obtain ⟨D,hd,hh⟩ := mem_biUnion.mp he
  obtain ⟨hm,hc⟩ := mem_filter.mp hd
  exact mem_union_right _ (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨ha hm,hc⟩,
    kids_subset h zero_lt_one le_rfl hh⟩)

lemma strong_subset (h : τ ≤ σ) : strong G f d σ ⊆ strong G f d τ :=
  grow_subset h (grow_subset h (grow_subset h (Subset.refl _)))

lemma extra_subset (h : τ ≤ σ) (hw : 0 < w) (hu : u ≤ v) :
    extra G f d σ w u ⊆ extra G f d τ w v := by
  intro X hx
  rcases mem_union.mp hx with he | he
  · exact mem_union_left _ (strong_subset h he)
  obtain ⟨D,hd,hh⟩ := mem_biUnion.mp he
  obtain ⟨hm,hc⟩ := mem_filter.mp hd
  exact mem_union_right _ (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨strong_subset h hm,hc⟩,
    kids_subset h hw (div_le_div_of_nonneg_right hu hw.le) hh⟩)

lemma high_subset {f : ℕ → Finset V → ℝ} (hu : u ≤ v) :
    high G f m d σ u ⊆ high G f m d σ v := by
  intro X hx
  obtain ⟨t,ht,he⟩ := mem_collect.mp hx
  exact mem_collect.mpr ⟨t,ht,extra_subset le_rfl zero_lt_one hu he⟩

lemma threshold_le (d : ℕ) (h : τ ≤ σ) (hs : 0 ≤ σ) : τ ≤ threshold d σ :=
  h.trans (le_mul_of_one_le_left hs (one_le_pow₀ (by norm_num)))

omit [DecidableEq V] in
lemma cover_subset {I X : Finset V} (h : Covers I X A') (hs : A ⊆ A') :
    Covers I X A :=
  ⟨h.1,fun E he => h.2 E (hs he)⟩

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
