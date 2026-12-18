-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
/-  **9.6** — the proof.

    The proof uses the paper's own parenthetical on printed p. 2, *"(Note that if `G` is a
    double split graph then so is `Ḡ`.)"*, which cites nothing.  It lives in the statement-free
    module `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitSelfComplementary`, not in
    `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.RecalcitrantInF5` (which re-exports it).  The reason
    is the import order: `RecalcitrantInF5` imports
    `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S09.Thm_9_7`, which imports this module, so this
    module cannot import `RecalcitrantInF5`.  Nothing in the mathematics is circular: the
    paper's 9.7 cites 9.6, never the reverse. -/

module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Knots
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm96Assembly
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DegenerateK4AppearanceYieldsStriation
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BipartiteK4AppearanceHasAtLeastEightVertices
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.MaximalStriationForcesThm96Conclusion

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S09

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Knots Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Knots.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


theorem thm_9_6 (G : SimpleGraph V) (hG : Berge G)
    (hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hdegGc : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    IsDoubleSplitGraph G ∨
    AdmitsBalancedSkewPartition G ∨
    (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
    (¬ Appears G (⊤ : SimpleGraph (Fin 4)) ∧ ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4))) := by
  exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm96Assembly.thm_9_6_of_steps G hG hdegG hdegGc hnoL33
    (fun Gx => Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DegenerateK4AppearanceYieldsStriation.degenerateK4AppearanceYieldsStriation Gx)
    (fun Gx => Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BipartiteK4AppearanceHasAtLeastEightVertices.BipartiteK4AppearanceHasAtLeastEightVertices Gx)
    (fun Gx => Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.MaximalStriationForcesThm96Conclusion.maximalStriationForcesThm96Conclusion Gx)


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S09
