-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.tacticAnalysis.introMerge false
set_option linter.overlappingInstances false
set_option linter.tacticAnalysis.rwaSuggestion false
set_option linter.dupNamespace false

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas

theorem Thm123Claim3RungEdgeCharacterization {V : Type*}
    (G : SimpleGraph V) (B C : Set V) (f R₂ : List V) (f₁ fk a₂ : V)
    (hf₁a₂ : G.Adj f₁ a₂)
    (hNoTailA₂ : ∀ u ∈ f, u ≠ f₁ → ¬ G.Adj u a₂)
    (hR₂BC : ∀ v ∈ R₂, v ≠ a₂ → v ∈ B ∪ C)
    (hattuniq : ∀ u ∈ f, (∃ y ∈ B ∪ C, G.Adj u y) → u = fk)
    (hfkNoR₂ : ∀ v ∈ R₂, ¬ G.Adj fk v) :
    ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂)) := by
  intro u hu v hv
  constructor
  · intro huv
    by_cases hva₂ : v = a₂
    · subst v
      refine ⟨?_, rfl⟩
      by_contra huf₁
      exact hNoTailA₂ u hu huf₁ huv
    · have hvBC := hR₂BC v hv hva₂
      have hufk := hattuniq u hu ⟨v, hvBC, huv⟩
      subst u
      exact (hfkNoR₂ v hv huv).elim
  · rintro ⟨rfl, rfl⟩
    exact hf₁a₂

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
