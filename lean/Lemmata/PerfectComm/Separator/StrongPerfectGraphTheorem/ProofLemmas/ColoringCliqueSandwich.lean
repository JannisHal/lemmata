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

/-- A `k`-coloring together with a clique of cardinality `k` pins down the
chromatic and clique numbers of a finite simple graph. -/
theorem ColoringCliqueSandwich
    {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) (k : ℕ)
    (hcolor : K.Colorable k)
    (hclique : ∃ Q : Finset W,
      K.IsClique (↑Q : Set W) ∧ Q.card = k) :
    K.chromaticNumber = (K.cliqueNum : ℕ∞) := by
  obtain ⟨Q, hQclique, hQcard⟩ := hclique
  apply le_antisymm
  · calc
      K.chromaticNumber ≤ (k : ℕ∞) :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolor
      _ = (Q.card : ℕ∞) := by exact_mod_cast hQcard.symm
      _ ≤ (K.cliqueNum : ℕ∞) := by exact_mod_cast hQclique.card_le_cliqueNum
  · exact K.cliqueNum_le_chromaticNumber

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
