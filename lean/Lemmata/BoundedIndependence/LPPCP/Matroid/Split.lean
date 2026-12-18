module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Lemmata.BoundedIndependence.LPPCP.Source

/-! Equal-size forbidden neighborhoods give an elementary split matroid. Below
full size at most one upper bound can be tight. Ground sets need not be words. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.Bases
variable {X E : Type} [DecidableEq E] {m d : ℕ} {A : X → Finset E}

structure Packing (A : X → Finset E) (m d : ℕ) : Prop where
  bound : d ≤ m
  size : ∀ i, (A i).card = m
  separate : ∀ i j, i ≠ j → (A i ∩ A j).card + 2*d ≤ m

def Allowed (A : X → Finset E) (m d : ℕ) (I : Finset E) :=
  I.card ≤ m ∧ ∀ i, (I ∩ A i).card ≤ m-d

namespace Packing
variable (H : Packing A m d) {I J : Finset E}

include H in
lemma unique (hi : I.card < m) {i j : X}
    (h₁ : (I ∩ A i).card = m-d) (h₂ : (I ∩ A j).card = m-d) : i = j := by
  by_contra hn
  have hu : (I ∩ A i ∪ I ∩ A j).card ≤ I.card := card_le_card (union_subset inter_subset_left inter_subset_left)
  have he : ((I ∩ A i) ∩ (I ∩ A j)).card ≤ (A i ∩ A j).card := card_le_card (by
    intro x hx; simp only [mem_inter] at *; exact ⟨hx.1.2,hx.2.2⟩)
  have := H.separate i j hn
  have := card_union_add_card_inter (I ∩ A i) (I ∩ A j)
  omega

include H in
theorem augment (hi : Allowed A m d I) (hj : Allowed A m d J) (hlt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ Allowed A m d (insert e I) := by
  have hm := hlt.trans_le hj.1
  have pick : ∃ e ∈ J, e ∉ I ∧ ∀ j, (I ∩ A j).card = m-d → e ∉ A j := by
    by_cases h : ∃ i, (I ∩ A i).card = m-d
    · obtain ⟨i,h₁⟩ := h
      have hd : (I \ A i).card < (J \ A i).card := by
        have := card_inter_add_card_sdiff I (A i); have := card_inter_add_card_sdiff J (A i)
        have := hj.2 i; omega
      obtain ⟨e,he,hn⟩ := exists_mem_notMem_of_card_lt_card hd
      obtain ⟨he,hout⟩ := mem_sdiff.mp he
      refine ⟨e,he,fun hin => hn (mem_sdiff.mpr ⟨hin,hout⟩),fun j h₂ => ?_⟩
      rwa [← H.unique hm h₁ h₂]
    · obtain ⟨e,he,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
      exact ⟨e,he,hn,fun j heq => (h ⟨j,heq⟩).elim⟩
  obtain ⟨e,he,hn,hout⟩ := pick
  refine ⟨e,he,hn,(card_insert_le ..).trans hm,fun j => ?_⟩
  by_cases hb : e ∈ A j
  · rw [insert_inter_of_mem hb]
    exact (card_insert_le ..).trans (lt_of_le_of_ne (hi.2 j) fun h => hout j h hb)
  · rw [insert_inter_of_notMem hb]; exact hi.2 j

/-- The independence system as a mathlib matroid, with the entire type as ground. -/
def matroid (H : Packing A m d) : Matroid E :=
  (IndepMatroid.ofFinset Set.univ (Allowed A m d) (by simp [Allowed])
    (fun _ _ h h' => ⟨(card_le_card h').trans h.1,fun i =>
      (card_le_card (inter_subset_inter h' Subset.rfl)).trans (h.2 i)⟩)
    (fun _ _ => H.augment) (fun _ _ => Set.subset_univ _)).matroid

@[simp] lemma ground : H.matroid.E = Set.univ := rfl

lemma indep_iff : H.matroid.Indep (I : Set E) ↔ Allowed A m d I := by
  rw [matroid,IndepMatroid.matroid_indep_iff]
  exact IndepMatroid.ofFinset_indep _ _ _ _ _ _

lemma full (hi : Allowed A m d I) (h : I.card = m) : H.matroid.IsBase (I : Set E) := by
  apply (H.indep_iff.mpr hi).isBase_of_forall_insert
  intro e he hin
  have hn : e ∉ I := he.2
  rw [← coe_insert,H.indep_iff] at hin
  have := hin.1; rw [card_insert_of_notMem hn,h] at this; omega

lemma base_size (hi : Allowed A m d I) (h : I.card = m) (hj : H.matroid.IsBase (J : Set E)) :
    J.card = m := by
  simpa [h] using hj.ncard_eq_ncard_of_isBase (H.full hi h)
end Packing

/-- Columns are exactly all bases of the indicated matroid, not just code transversals. -/
abbrev Base (M : Matroid E) := {B : Finset E // M.IsBase (B : Set E)}

def outside (M : Matroid E) (A : X → Finset E) (i : X) (B : Base M) := (B.val \ A i).card

def gap (M : Matroid E) (A : X → Finset E) (m : ℕ) (η : ℝ) (i : X) (B : Base M) :=
  (outside M A i B : ℝ) / m - η

lemma Packing.lower (H : Packing A m d) {I : Finset E} (hi : Allowed A m d I) (h : I.card = m)
    (i : X) (B : Base H.matroid) : d ≤ outside H.matroid A i B := by
  have hm := H.base_size hi h B.property
  have hu := (H.indep_iff.mp B.property.indep).2 i
  have := card_inter_add_card_sdiff B.val (A i); have := H.bound
  unfold outside; omega
end LPPCP.Bases
