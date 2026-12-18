-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.MinimalThreeTerminalWitnesses

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT

theorem minimalThreeTerminalWitnesses
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (hmeet : ∀ i : Fin 3, ∃ f ∈ F, f ∈ N i)
    (hsep : ∀ w ∈ F, ∀ i j : Fin 3, i ≠ j → ¬ (w ∈ N i ∧ w ∈ N j))
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ f ∈ S, f ∈ N i) → F.ncard ≤ S.ncard) :
    ∃ v : Fin 3 → V,
      (∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i) ∧
      (∀ i j : Fin 3, i ≠ j → v i ≠ v j) ∧
      (∀ S : Set V, S ⊆ F → ConnectedSet G S →
        (∀ i : Fin 3, v i ∈ S) → S = F) := by
  classical
  choose v hvF hvN using hmeet
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hvF i, hvN i⟩
  · intro i j hij hvij
    apply (hsep (v i) (hvF i) i j hij)
    refine ⟨hvN i, ?_⟩
    rw [hvij]
    exact hvN j
  · intro S hSF hconnected hvS
    apply Set.eq_of_subset_of_ncard_le hSF
    · apply hmin S hSF hconnected
      intro i
      exact ⟨v i, hvS i, hvN i⟩

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.MinimalThreeTerminalWitnesses
