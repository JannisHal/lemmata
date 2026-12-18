module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Exponential
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Simultaneous greedy optimization on a chain of sets, proved by
augmentation. This lets a single base certify the upper bound for
a nonnegative weight function via its level sets.
-/
namespace Rules
variable {E X : Type} [DecidableEq E] (G : Rules E X)

lemma empty : G.Indep ∅ := by simp [Indep,Fits]

def Best (S B : Finset E) : Prop :=
  ∀ T : Finset E, G.Indep T → T ⊆ S → T.card ≤ (S ∩ B).card

variable {G} {I W B C : Finset E}

lemma Best.grow (h : G.Best W B) (hBC : B ⊆ C) : G.Best W C :=
  fun _ ht hs => (h _ ht hs).trans (card_le_card (inter_subset_inter (Subset.refl _) hBC))

lemma inside (hi : G.Indep I) (hw : I ⊆ W) :
    ∃ B, G.Indep B ∧ I ⊆ B ∧ B ⊆ W ∧ G.Best W B := by
  classical
  let L := W.powerset.filter fun B => G.Indep B ∧ I ⊆ B
  have hn : L.Nonempty :=
    ⟨I,mem_filter.mpr ⟨mem_powerset.mpr hw,hi,Subset.refl _⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image L Finset.card hn
  obtain ⟨hc,hj,hs⟩ := mem_filter.mp hB
  have hbw := mem_powerset.mp hc
  refine ⟨B,hj,hs,hbw,?_⟩
  intro T ht htw
  rw [inter_eq_right.mpr hbw]
  by_contra! h
  obtain ⟨e,he,hne,he'⟩ := augment hj ht h
  have hmem : insert e B ∈ L := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset (htw he) hbw),he',hs.trans (subset_insert _ _)⟩
  have hh := hmax _ hmem
  rw [card_insert_of_notMem hne] at hh
  omega

variable (G)

lemma chain_fit (T : Finset (Finset E)) (W : Finset E)
    (ht : ∀ S ∈ T, S ⊆ W) (hc : ∀ S ∈ T, ∀ U ∈ T, S ⊆ U ∨ U ⊆ S) :
    ∃ B, G.Indep B ∧ B ⊆ W ∧ ∀ S ∈ T, G.Best S B := by
  induction ht' : T.card generalizing T W with
  | zero =>
    rw [card_eq_zero.mp ht']
    exact ⟨∅,G.empty,empty_subset _,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,hmax⟩ := exists_max_image T Finset.card (card_pos.mp (by omega))
    have hh : ∀ U ∈ T.erase S, U ⊆ S := by
      intro U hu
      have hm := mem_of_mem_erase hu
      exact (hc U hm S hS).elim id (fun h => (eq_of_subset_of_card_le h
        (hmax _ hm)).ge)
    have hc' : ∀ U ∈ T.erase S, ∀ V ∈ T.erase S, U ⊆ V ∨ V ⊆ U := by
      exact fun _ h _ h' => hc _ (mem_of_mem_erase h) _ (mem_of_mem_erase h')
    obtain ⟨I,hi,hs,hh'⟩ := ih _ _ hh hc' (by rw [card_erase_of_mem hS,ht']; simp)
    obtain ⟨B,hB,hsub,hbs,hbest⟩ := inside hi hs
    refine ⟨B,hB,hbs.trans (ht S hS),?_⟩
    intro U hu
    by_cases h : U = S
    · exact h.symm ▸ hbest
    · exact (hh' U (mem_erase.mpr ⟨h,hu⟩)).grow hsub

lemma chain_base [Fintype E] (h : ∃ B, G.Base B) (T : Finset (Finset E))
    (hc : ∀ S ∈ T, ∀ U ∈ T, S ⊆ U ∨ U ⊆ S) :
    ∃ B, G.Base B ∧ ∀ S ∈ T, G.Best S B := by
  obtain ⟨I,hi,_,hbest⟩ := G.chain_fit T univ (fun _ _ => subset_univ _) hc
  obtain ⟨B,hb,hsub⟩ := G.full hi h
  exact ⟨B,hb,fun S hS => (hbest S hS).grow hsub⟩

end Rules

end FixedHost.Rank.SplitMatroid
