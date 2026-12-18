-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
/-  One numbered statement of the paper per module.  The module docstring below describes the
    whole of Section 17. -/

module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.RousselRubio
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.TriangleCatching
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm172Core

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
# Section 17 — Another extension of the Roussel–Rubio lemma

The five numbered statements 17.1 … 17.5 of Chudnovsky–Robertson–Seymour–Thomas,
*The Strong Perfect Graph Theorem* (published/Annals version, printed pages
102–109).

Every defined term used here already lives in an imported module; nothing is
restated:

* `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core` — `IsPathList`, `IsPathFrom`, `IsAntipathFrom`,
  `pathLength`, `SPGT.interior`, `VertexComplete`, `VertexAnticomplete`,
  `EdgeComplete`, `ConnectedSet`, `AnticonnectedSet`;
* `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.RousselRubio` — `IsTriangle` (§2's *triangle*);
* `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.TriangleCatching` — `IsReflectionOfTriangle` (§17's
  *reflection*), `Catches` (§17's *catch*);
* `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes` — `InF7` (the class `F₇` of §1).

Encoding conventions:

* a *path* of the paper is the list `p : List V` of its vertices in order,
  together with `IsPathList G p`; its length is `pathLength p`, its interior `P*`
  is `SPGT.interior p` (always written qualified — a bare `interior` is Mathlib's
  topological one), and `V(P)` is `{w : V | w ∈ p}`;
* "`X ⊆ V(G) \ V(P)`" is `∀ w ∈ p, w ∉ X`;
* an "`X`-complete vertex" is `VertexComplete G v X` and an "`X`-complete edge" is
  `EdgeComplete G X u v`;
* **the number of `X`-complete edges of `P`.**  Paths of the paper are *induced*
  subgraphs, so the edges of `P` are exactly the adjacent pairs of vertices of
  `P`, and their number is
  `{e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}.ncard` —
  a set of *unordered* pairs, so each edge is counted exactly once (this is the
  convention already used in `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S02`);
* the paper's `pₙ₋₁` is written `pn1` (the subscript minus `₋` is not a Lean
  identifier character), pinned down by `p.dropLast.getLast? = some pn1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S17

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.RousselRubio Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.RousselRubio.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.TriangleCatching Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.TriangleCatching.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **17.2** (printed p. 104).

PAPER: *"Let `G ∈ F₇`, and let `F,Y ⊆ V(G)` be disjoint, such that `F` is
connected and `Y` is anticonnected.  Let `a₀,b₀ ∈ V(G) \ (F ∪ Y)` and `a,b ∈ F`
such that `a`-`a₀`-`b₀`-`b` is a 3-edge path in `G`.  Suppose that:*

* *`a₀,b₀` are both `Y`-complete, and `a,b` are not `Y`-complete,*
* *the only neighbours of `a₀,b₀` in `F` are `a` and `b` respectively,*
* *`F \ {a}` and `F \ {b}` are both connected.*

*Then either:*

*1. there is a vertex in `Y` with no neighbour in `F`, or*

*2. there are two nonadjacent vertices `y₁,y₂ ∈ Y`, such that `a` is the only
neighbour of `y₁` in `F`, and `b` is the only neighbour of `y₂` in `F`."*

Encoding notes.

* *"`a`-`a₀`-`b₀`-`b` is a 3-edge path in `G`"* is `IsPathList G [a, a₀, b₀, b]`:
  paths of the paper are induced, and a four-vertex list has length `3`.
* *"the only neighbours of `a₀` in `F` are `a`"* is the set equality
  `{f ∈ F | G.Adj a₀ f} = {a}`, and likewise for `b₀`, `y₁`, `y₂`.
* *"there is a vertex in `Y` with no neighbour in `F`"* is
  `∃ y ∈ Y, VertexAnticomplete G y F`.
* *"two nonadjacent vertices `y₁,y₂ ∈ Y`"* is `∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂`;
  their distinctness is not stated separately by the paper (and follows, since
  `a ≠ b`). -/
theorem thm_17_2 (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a}) (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) (hFb : ConnectedSet G (F \ {b})) :
    (∃ y ∈ Y, VertexAnticomplete G y F) ∨
    (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
      {f ∈ F | G.Adj y₁ f} = {a} ∧ {f ∈ F | G.Adj y₂ f} = {b}) := by
  exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm172Core.main G hG F Y hFY hF hY a₀ b₀ a b
    ha₀ hb₀ ha hb hpath ha₀Y hb₀Y haY hbY ha₀F hb₀F hFa hFb


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S17
