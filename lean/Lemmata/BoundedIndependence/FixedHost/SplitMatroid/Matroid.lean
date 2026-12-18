module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Caps
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Realize the finite base family as the bases of a Mathlib matroid.
For the optimization statements we retain the equivalent finite-set
description so cardinalities and weights have their usual finite sums.
-/
namespace Rules
variable {E X : Type} [DecidableEq E] (G : Rules E X)

def BaseSet (S : Set E) : Prop := ∃ B, G.Base B ∧ (↑B : Set E) = S

lemma set_exchange : Matroid.ExchangeProperty G.BaseSet := by
  rintro _ _ ⟨I,hI,rfl⟩ ⟨J,hJ,rfl⟩ a ⟨ha,ha'⟩
  obtain ⟨e,he,hne,hh⟩ := exchange hI hJ ha ha'
  exact ⟨e,⟨he,hne⟩,_,hh,by simp⟩

variable [Fintype E]

def realize (h : ∃ B, G.Base B) : Matroid E :=
  Matroid.ofIsBaseOfFinite Set.finite_univ G.BaseSet
    (by obtain ⟨B,hB⟩ := h; exact ⟨B,_,hB,rfl⟩) G.set_exchange
    (fun S _ => Set.subset_univ S)

@[simp] lemma whole (h : ∃ B, G.Base B) : (G.realize h).E = Set.univ := rfl

@[simp] lemma isBase (h : ∃ B, G.Base B) (B : Finset E) :
    (G.realize h).IsBase B ↔ G.Base B := by
  change G.BaseSet B ↔ _
  constructor
  · rintro ⟨B',hb,he⟩
    exact Finset.coe_injective he ▸ hb
  · exact fun hb => ⟨B,hb,rfl⟩

omit [Fintype E] in
lemma full {I : Finset E} (hi : G.Indep I) (h : ∃ B, G.Base B) :
    ∃ B, G.Base B ∧ I ⊆ B := by
  induction ht : G.rank - I.card generalizing I with
  | zero =>
    exact ⟨I,⟨by have := hi.1; omega,hi.2⟩,Subset.refl _⟩
  | succ k ih =>
    obtain ⟨J,hJ⟩ := h
    obtain ⟨a,_,ha,ha'⟩ := augment hi hJ.indep (by rw [hJ.1]; omega)
    have hk : G.rank - (insert a I).card = k := by rw [card_insert_of_notMem ha]; omega
    obtain ⟨B,hB,hsub⟩ := ih ha' hk
    exact ⟨B,hB,Subset.trans (subset_insert _ _) hsub⟩

end Rules

end FixedHost.Rank.SplitMatroid
