-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.RousselRubio
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.TriangleCatching
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Endgame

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


/-- **17.5** — the main result of Section 17 (printed p. 105).

PAPER: *"Let `G ∈ F₇` and let `P` be an odd path in `G` with length `> 1`, with
vertices `p₁,…,pₙ` in order.  Let `X,Y ⊆ V(G) \ V(P)` be anticonnected sets, such
that `X ∪ Y` is anticonnected, `p₁` is `X`-complete, and `pₙ` is the unique
`Y`-complete vertex in `P`.  (Note that `X,Y` need not be disjoint.)  Let
`z ∈ V(G) \ (X ∪ Y ∪ V(P))`, complete to `X ∪ Y` and with no neighbours in `P`.
Then an odd number of edges of `P` are `X`-complete."*

(Preceded by: *"… Incidentally, unlike 2.9, what we are going to prove here is not
true for general Berge graphs — we need the hypothesis that `G ∈ F₇`."*)

Note that, unlike 17.4, this statement does **not** assume that `pₙ` fails to be
`X`-complete.  For the edge-counting convention see the module docstring. -/
theorem thm_17_5 (G : SimpleGraph V) (hG : InF7 G)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hodd : Odd (pathLength p)) (hlen : 1 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (X Y : Set V) (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hXYa : AnticonnectedSet G (X ∪ Y))
    (hp₁X : VertexComplete G p₁ X)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (z : V) (hz : z ∉ X ∪ Y) (hzP : z ∉ p)
    (hzXY : VertexComplete G z (X ∪ Y))
    (hznb : VertexAnticomplete G z {w : V | w ∈ p}) :
    Odd {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}.ncard := by
  classical
  by_contra hnotOdd
  have heven : Even {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p,
      e = s(u, v) ∧ EdgeComplete G X u v}.ncard :=
    Nat.not_odd_iff_even.mp hnotOdd
  let c₀ : Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Optimal.Counterexample G z :=
    { X := X
      Y := Y
      core :=
        { p := p
          p₁ := p₁
          pₙ := pₙ
          hp := ⟨hp, hhead, hlast⟩
          hodd := hodd
          hlong := hlen
          houtX := hXP
          houtY := hYP
          hp₁X := hp₁X
          hYuniq := hYuniq
          hzP := hzP
          hzanti := hznb
          heven := heven }
      hXa := hXa
      hYa := hYa
      hXYa := hXYa
      hz := hz
      hzXY := hzXY }
  obtain ⟨c, hopt⟩ :=
    Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Optimal.exists_optimal c₀
  exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Endgame.optimal_counterexample_absurd
    G hG z c hopt


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S17
