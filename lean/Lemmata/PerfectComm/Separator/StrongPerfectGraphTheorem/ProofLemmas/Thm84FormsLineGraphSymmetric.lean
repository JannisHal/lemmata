-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.FormsLineGraphForcesRungSymmetry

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

/-!
# Alias: a family of rungs that forms a line graph is edge-indexed

This module is a **thin re-export** of
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.FormsLineGraphForcesRungSymmetry.formsLineGraph_forces_rung_symmetry`,
kept because `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem/Statements/S08/Thm_8_4.lean` cites it under this name.  All the
mathematics, the passage of the paper it transcribes, the reason the on-the-nose form
`R u v = R v u` is **false**, the three lemmas `rung_end_unique`, `rung_ends_swap`,
`strip_inter_eq_union`, and the proof itself are documented in
`FormsLineGraphForcesRungSymmetry.lean`.  Do not duplicate content here.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm84FormsLineGraphSymmetric

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.StripSystems Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.StripSystems.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A choice of rungs that forms a line graph is edge-indexed**: reversing the orientation of an
edge of `J` reverses the chosen rung.  Alias for
`FormsLineGraphForcesRungSymmetry.formsLineGraph_forces_rung_symmetry`. -/
theorem formsLineGraph_symm {U W : Type*} [Fintype U] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H) :
    ∀ u v : U, J.Adj u v → R v u = (R u v).reverse :=
  Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.FormsLineGraphForcesRungSymmetry.formsLineGraph_forces_rung_symmetry
    G J hJ S N hSN H R hForms

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm84FormsLineGraphSymmetric
