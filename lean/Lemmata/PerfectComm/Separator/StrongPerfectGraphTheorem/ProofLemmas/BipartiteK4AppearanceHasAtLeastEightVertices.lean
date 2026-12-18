-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
/-  Proof of the 9.6 leaf `BipartiteK4AppearanceHasAtLeastEightVertices`.

PAPER (9.6, printed p. 55): *"We may assume that there is an appearance of `K₄` in one of
`G, Ḡ`, and consequently `|V(G)| ≥ 8`."*

The counting behind the *"consequently"* — a bipartite subdivision of `K₄` has at least eight
edges, and the vertex set of the appearance is in bijection with that edge set through the
isomorphism `L(H) ≃g G|K` — is already carried out in
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.K4AppearanceEightVertices`; this file is the one-line consequence. -/

module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.K4AppearanceEightVertices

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BipartiteK4AppearanceHasAtLeastEightVertices

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT

theorem BipartiteK4AppearanceHasAtLeastEightVertices
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (happears : Appears G (⊤ : SimpleGraph (Fin 4))) :
    8 ≤ Nat.card V :=
  Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.K4AppearanceEightVertices.eight_le_card_of_appears G happears

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BipartiteK4AppearanceHasAtLeastEightVertices
