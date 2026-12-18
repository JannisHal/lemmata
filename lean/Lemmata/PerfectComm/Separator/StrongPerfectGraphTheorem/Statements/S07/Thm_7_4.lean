-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
/-  One numbered statement of the paper per module.  The module docstring below describes the
    whole of Section 7. -/

module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm74Proof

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
# Section 7 — Rung replacement

The five numbered statements 7.1–7.5 of Chudnovsky–Robertson–Seymour–Thomas,
*The Strong Perfect Graph Theorem* (published/Annals version, printed pages 34–39).

All defined terms are imported and never restated: *track*, *`k`-connected* from
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks`; *prism* / *form a prism* / *long* and the §10 notions
*saturates* and *major with respect to a prism* from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms`;
*Berge*, *anticonnected*, *path*, *length*, *`Y`-complete* from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core`;
*appearance*, *(non)degenerate appearance*, *`J`-enlargement* from
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances`; *overshadowed appearance* from
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed`; *balanced skew partition* from
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions`.

Encoding conventions:

* the paper's indices `1,2,3` are `0,1,2 : Fin 3`, so the triangles of a prism are
  `{a 0, a 1, a 2}` and `{b 0, b 1, b 2}` (this matches `Prisms.FormPrism`);
* a path (of the paper: an *induced* path) is the list of its vertices in order, and a
  track (a not-necessarily-induced path of a host graph) likewise;
* "a path in `G \ Y`" is a path of `G` none of whose vertices lies in `Y`.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S07

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **7.4** (printed p. 35)

PAPER: *"Let `G` be Berge, and for `1 ≤ i ≤ 3` let `Pᵢ` be a path of even length `≥ 2`, from
`aᵢ` to `bᵢ`, such that these three paths form a prism with triangles `A = {a₁, a₂, a₃}` and
`B = {b₁, b₂, b₃}`.  Let `P₁'` be a path from `a₁'` to `b₁`, such that `P₁', P₂, P₃` also
form a prism.  Let `y ∈ V(G)` have at least two neighbours in `A` and in `B`.  Then it also
has at least two neighbours in `{a₁', a₂, a₃}`."*

Notes on the transcription.

* *"`P₁', P₂, P₃` also form a prism"*: since `P₁'` has ends `a₁'` and `b₁` and `P₂, P₃` keep
  their ends, the triangles of that prism are `{a₁', a₂, a₃}` and `{b₁, b₂, b₃}`; the first
  is the family `![a₁', a 1, a 2] : Fin 3 → V`.
* *"`y` has at least two neighbours in `A` and in `B`"* is verbatim the §10 notion *major
  with respect to the prism* (`MajorForPrism`), so it is written that way; the conclusion
  concerns only the new triangle, and says that at least two of `a₁', a₂, a₃` are neighbours
  of `y`. -/
theorem thm_7_4 (G : SimpleGraph V) (hG : Berge G) (a b : Fin 3 → V) (P₁ P₂ P₃ : List V)
    (hprism : FormPrism G a b P₁ P₂ P₃)
    (heven₁ : Even (pathLength P₁)) (heven₂ : Even (pathLength P₂))
    (heven₃ : Even (pathLength P₃))
    (hlen₁ : 2 ≤ pathLength P₁) (hlen₂ : 2 ≤ pathLength P₂) (hlen₃ : 2 ≤ pathLength P₃)
    (a₁' : V) (P₁' : List V) (hP₁' : IsPathFrom G P₁' a₁' (b 0))
    (hprism' : FormPrism G ![a₁', a 1, a 2] b P₁' P₂ P₃)
    (y : V) (hy : MajorForPrism G a b y) :
    2 ≤ (({a₁', a 1, a 2} : Set V) ∩ G.neighborSet y).ncard := by
  exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm74Proof.replacement_neighbors
    (R := ![P₁, P₂, P₃]) hG hprism heven₂ heven₃ hlen₂ hlen₃ hprism' hy


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S07
