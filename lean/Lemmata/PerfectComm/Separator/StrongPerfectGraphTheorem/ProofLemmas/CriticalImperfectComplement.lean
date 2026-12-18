-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S01.Thm_1_1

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

/-- A finite graph that is nonperfect while all of its proper induced subgraphs
are perfect has the same critical-imperfect property after complementation. -/
theorem CriticalImperfectComplement
    {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ SPGT.IsPerfect K)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → SPGT.IsPerfect (K.induce X)) :
    ¬ SPGT.IsPerfect (Kᶜ) ∧
      ∀ X : Set W, X ≠ Set.univ → SPGT.IsPerfect ((Kᶜ).induce X) := by
  constructor
  · intro hKcperfect
    apply hKnonperfect
    simpa using Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem.SPGT.thm_1_1 Kᶜ hKcperfect
  · intro X hX
    letI : Fintype X := Fintype.ofFinite X
    have hperfect : SPGT.IsPerfect (K.induce X) := hKproper X hX
    have hcompl : SPGT.IsPerfect (K.induce X)ᶜ :=
      Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem.SPGT.thm_1_1 (K.induce X) hperfect
    have hinduce : (K.induce X)ᶜ = (Kᶜ).induce X := by
      ext u v
      simp [SimpleGraph.compl_adj, Subtype.ext_iff]
    rw [hinduce] at hcompl
    exact hcompl

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
