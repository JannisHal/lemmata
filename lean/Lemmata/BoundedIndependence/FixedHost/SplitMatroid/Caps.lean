module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Exponential
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Elementary split matroids from caps on intersections with sets.
We prove the independent-set augmentation property directly. At
most one cap can be tight below full rank, since two tight caps
would have too large an intersection.
-/

structure Rules (E X : Type) [DecidableEq E] where
  rank : ℕ
  flat : X → Finset E
  cap : X → ℕ
  separate : ∀ i j, i ≠ j → (flat i ∩ flat j).card + rank ≤ cap i + cap j

namespace Rules
variable {E X : Type} [DecidableEq E] (G : Rules E X)

def Fits (S : Finset E) : Prop := ∀ i, (S ∩ G.flat i).card ≤ G.cap i
def Indep (S : Finset E) : Prop := S.card ≤ G.rank ∧ G.Fits S
def Base (S : Finset E) : Prop := S.card = G.rank ∧ G.Fits S

variable {G} {I J : Finset E}

lemma Base.indep (h : G.Base I) : G.Indep I := ⟨h.1.le,h.2⟩
lemma Indep.sub (h : G.Indep I) (hJ : J ⊆ I) : G.Indep J :=
  ⟨(card_le_card hJ).trans h.1,fun i =>
    (card_le_card (inter_subset_inter hJ (Subset.refl _))).trans (h.2 i)⟩

lemma unique_tight (hI : I.card < G.rank) {i j : X}
    (hi : (I ∩ G.flat i).card = G.cap i) (hj : (I ∩ G.flat j).card = G.cap j) :
    i = j := by
  by_contra hn
  have hc := G.separate i j hn
  have hk := card_inter_add_card_union (I ∩ G.flat i) (I ∩ G.flat j)
  have he : ((I ∩ G.flat i) ∩ (I ∩ G.flat j)).card ≤ (G.flat i ∩ G.flat j).card :=
    card_le_card (inter_subset_inter inter_subset_right inter_subset_right)
  have hu : ((I ∩ G.flat i) ∪ (I ∩ G.flat j)).card ≤ I.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  omega

lemma extend_one (h : G.Indep I) (hI : I.card < G.rank) {a : E}
    (ha : ∀ i, (I ∩ G.flat i).card = G.cap i → a ∉ G.flat i) :
    G.Indep (insert a I) := by
  refine ⟨(card_insert_le _ _).trans hI,?_⟩
  intro i
  by_cases hm : a ∈ G.flat i
  · have hh := lt_of_le_of_ne (h.2 i) (fun he => ha i he hm)
    rw [insert_inter_of_mem hm]
    exact (card_insert_le _ _).trans hh
  · rw [insert_inter_of_notMem hm]
    exact h.2 i

lemma augment (hi : G.Indep I) (hj : G.Indep J) (hij : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ G.Indep (insert e I) := by
  have hI := hij.trans_le hj.1
  by_cases h : ∃ i, (I ∩ G.flat i).card = G.cap i
  · obtain ⟨i,ht⟩ := h
    have hh : (I \ G.flat i).card < (J \ G.flat i).card := by
      have := hj.2 i
      have hi' := card_inter_add_card_sdiff I (G.flat i)
      have hj' := card_inter_add_card_sdiff J (G.flat i)
      omega
    obtain ⟨e,he,hn⟩ := exists_mem_notMem_of_card_lt_card hh
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    refine ⟨e,he,fun hm => hn (mem_sdiff.mpr ⟨hm,hne⟩),extend_one hi hI ?_⟩
    intro j ht'
    rw [unique_tight hI ht' ht]
    exact hne
  · obtain ⟨e,he,hn⟩ := exists_mem_notMem_of_card_lt_card hij
    exact ⟨e,he,hn,extend_one hi hI fun i hh => (h ⟨i,hh⟩).elim⟩

lemma exchange (hi : G.Base I) (hj : G.Base J) {a : E} (ha : a ∈ I) (ha' : a ∉ J) :
    ∃ e ∈ J, e ∉ I ∧ G.Base (insert e (I.erase a)) := by
  have h : (I.erase a).card < J.card := (card_erase_lt_of_mem ha).trans_eq
    (hi.1.trans hj.1.symm)
  obtain ⟨e,he,hne,hh⟩ := augment (hi.indep.sub (erase_subset _ _)) hj.indep h
  refine ⟨e,he,fun hm => hne (mem_erase.mpr ⟨fun h => ha' (h ▸ he),hm⟩),?_,hh.2⟩
  rw [card_insert_of_notMem hne,card_erase_add_one ha,hi.1]

end Rules

end FixedHost.Rank.SplitMatroid
