-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.DoubleDiamond
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.LongOddPrism
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S14.Thm_14_3
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.RecalcitrantInF5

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
# Section 14 — The double diamond

The three numbered statements 14.1–14.3 of Chudnovsky–Robertson–Seymour–Thomas, *The Strong
Perfect Graph Theorem* (published/Annals version, printed pages 87–91).

Every defined term used here is imported and never restated:

* *double diamond*, *cube*, *maximal cube*, *the graph formed by a cube*, *minor* and *major*
  (with respect to a maximal cube) come from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.DoubleDiamond`;
* *attachment* from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances`;
* the classes `F₅`, `F₆` from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes`;
* *recalcitrant* from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.LongOddPrism` (it is defined in §13);
* *proper 2-join* and *balanced skew partition* from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions`;
* *connected*, *complete to*, *anticomplete to* from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core`.

Encoding conventions:

* a cube is the quadruple of vertex sets `(A, B, C, D)`, and the vertex set `V(K)` of the
  graph `K = G|(A ∪ B ∪ C ∪ D)` that it forms is `A ∪ B ∪ C ∪ D`;
* *"the set of neighbours of `v` in `V(K)`"* is `G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)`, and
  *"the set of attachments of `F` in `V(K)`"* is `attachments G F (A ∪ B ∪ C ∪ D)`;
* *"`X` includes `S`"* is `S ⊆ X`;
* quantification over all finite graphs is `∀ (n : ℕ) (H : SimpleGraph (Fin n))`.

Published-vs-draft note: **14.3** is the published form, *"either one of `G, Ḡ` admits a
**proper** 2-join"* (the arXiv draft says *"a 2-join"*).

The closing sentence of 14.3, *"In particular, every recalcitrant graph belongs to `F₆`"*, has
no free `G` and is asserted by the paper outright, so it is a **separate, hypothesis-free**
  theorem `thm_14_3_recalcitrant` rather than a conjunct sitting under 14.3's hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S14

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.DoubleDiamond Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.DoubleDiamond.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.LongOddPrism Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.LongOddPrism.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **14.3**, final sentence (printed p. 91) — the closing corollary of 14.3, stated on its own
because the paper asserts it of *every* recalcitrant graph, under no hypothesis.

PAPER: *"In particular, every recalcitrant graph belongs to `F₆`."*

`G` here is an arbitrary finite graph (it is unrelated to the `G ∈ F₅` of `thm_14_3`);
*recalcitrant* is the four-bullet notion of §13. -/
theorem thm_14_3_recalcitrant (G : SimpleGraph V) (hG : SPGT.Recalcitrant G) : SPGT.InF6 G := by
  -- Printed p. 86: *"Certainly every recalcitrant graph belongs to `F₅`, by 10.6 and 9.7."*
  have hF5 : SPGT.InF5 G :=
    _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.RecalcitrantInF5.recalcitrant_inF5 G hG
  refine ⟨hF5, ?_⟩
  -- The remaining conjunct of `F₆`: `G` contains no double diamond.
  intro hdd
  -- 14.3 itself, applied to `G ∈ F₅`.
  rcases thm_14_3 G hF5 hdd with (h | h) | h
  · exact hG.2.2.1.1 h            -- `G` admits no proper 2-join
  · exact hG.2.2.1.2 h            -- nor does `Ḡ`
  · exact hG.2.2.2.2 h            -- `G` admits no balanced skew partition


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S14
