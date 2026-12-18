-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport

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

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT

/-- Every induced subgraph of a finite perfect graph is perfect. -/
theorem PerfectInducedSubgraph
    {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) (Y : Set W)
    (hK : IsPerfect K) :
    IsPerfect (K.induce Y) := by
  classical
  intro X
  let e : (K.induce Y).induce X ≃g K.induce (Subtype.val '' X) :=
    { Equiv.Set.image (Subtype.val : Y → W) X Subtype.val_injective with
      map_rel_iff' := by
        intro a b
        rfl }
  rw [Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport.chromaticNumber_iso e,
    Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport.cliqueNum_iso e]
  exact hK (Subtype.val '' X)

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
