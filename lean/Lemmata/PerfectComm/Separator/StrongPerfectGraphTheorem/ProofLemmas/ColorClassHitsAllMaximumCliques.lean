-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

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

/-- In a finite graph whose chromatic number equals its clique number, the
color class of any specified vertex is an independent set meeting every
maximum clique. -/
theorem ColorClassHitsAllMaximumCliques {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) (x : W)
    (hχ : K.chromaticNumber = (K.cliqueNum : ℕ∞)) :
    ∃ S : Set W, x ∈ S ∧ K.IsIndepSet S ∧
      ∀ Q : Finset W, K.IsClique (↑Q : Set W) → Q.card = K.cliqueNum →
        ∃ q : W, q ∈ Q ∧ q ∈ S := by
  classical
  have hcolor : K.Colorable K.cliqueNum := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hχ]
  obtain ⟨C⟩ := hcolor
  refine ⟨C.colorClass (C x), ?_, C.isIndepSet_colorClass (C x), ?_⟩
  · simp [SimpleGraph.Coloring.colorClass]
  · intro Q hQ hcard
    have hsurj : Set.SurjOn (⇑C) (↑Q : Set W) Set.univ :=
      C.surjOn_of_card_le_isClique hQ (by
        simpa only [Fintype.card_fin] using Nat.le_of_eq hcard.symm)
    obtain ⟨q, hq, hqx⟩ := hsurj (Set.mem_univ (C x))
    exact ⟨q, hq, hqx⟩

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
