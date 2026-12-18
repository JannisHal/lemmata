-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.SkewTools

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BalancedNestedSetsExcludePairTypes

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.SkewTools.SPGT

theorem balancedNestedSetsExcludePairTypes
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B L Y A₁ B₁ : Set V)
    (hbalanced : Balanced G L Y) (hA₁ : A₁ ⊆ L) (hB₁ : B₁ ⊆ Y) :
    ¬ IsPathPair G A B A₁ B₁ ∧ ¬ IsAntipathPair G A B A₁ B₁ := by
  constructor
  · intro hpair
    rcases hpair.2.2.2 with ⟨p, u, v, hu, hv, huv, hp, hint, hodd⟩
    exact hbalanced.1 u v p (hB₁ hu) (hB₁ hv) huv hp
      (fun x hx => hA₁ (hint x hx)) hodd
  · intro hpair
    rcases hpair.2.2.2 with ⟨p, u, v, hu, hv, huv, hp, hint, hodd⟩
    exact hbalanced.2 u v p (hA₁ hu) (hA₁ hv) huv hp
      (fun x hx => hB₁ (hint x hx)) hodd

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BalancedNestedSetsExcludePairTypes
