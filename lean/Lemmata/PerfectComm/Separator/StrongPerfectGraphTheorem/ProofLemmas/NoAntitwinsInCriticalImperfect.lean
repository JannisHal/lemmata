-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.AntitwinExtremalClique
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.AntitwinDualExtremalStableSet
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.AntitwinExtremalsForceProperInducedC5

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

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core

/-- A finite graph that is nonperfect while all of its proper induced
subgraphs are perfect has no distinct antitwin pair. -/
theorem NoAntitwinsInCriticalImperfect
    {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ SPGT.IsPerfect K)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → SPGT.IsPerfect (K.induce X)) :
    ¬ ∃ u v : W, u ≠ v ∧
      ∀ z : W, z ≠ u → z ≠ v → Xor' (K.Adj z u) (K.Adj z v) := by
  rintro ⟨u, v, huv, hanti⟩
  obtain ⟨D, hDsub, hDnonempty, hDclique, hDmax⟩ :=
    AntitwinExtremalClique K hKnonperfect hKproper u v huv hanti
  obtain ⟨R, hRsub, hRnonempty, hRstable, hRmax⟩ :=
    AntitwinDualExtremalStableSet K hKnonperfect hKproper u v huv hanti
  obtain ⟨S, hSproper, hSnonperfect⟩ :=
    AntitwinExtremalsForceProperInducedC5 K u v huv hanti D R
      hDsub hDnonempty hDclique hDmax hRsub hRnonempty hRstable hRmax
  exact hSnonperfect (hKproper S hSproper)

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
