-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
/-  Proof of statement 5.4 of Chudnovsky-Robertson-Seymour-Thomas,
    *The Strong Perfect Graph Theorem*.

    THE PAPER'S PROOF.  5.4 is stated in section 5 with "The proof of this will take
    several sections", and is proved in section 8:

        "We are now ready to prove 5.4, which we restate:
         8.6 Let G be Berge. ..."

    and the proof of 8.6 ends "This proves 5.4."  So the paper's proof of 5.4 is
    literally "8.6 is 5.4".  Accordingly this file cites `thm_8_6` and nothing else.

    The two Lean transcriptions are the same assertion, except that 8.6 quantifies the
    3-connected graph `J` over an arbitrary finite vertex type `U`, where 5.4 uses
    `Fin m`.  So 8.6 is the more general form and 5.4 is its instance at `U := Fin m`.  -/

module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S08.Thm_8_6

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S05

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **5.4** (printed p. 21)

PAPER: *"Let `G` be Berge.  Let `J` be a 3-connected graph, such that there is no
`J`-enlargement with a nondegenerate appearance in `G`.  Let `L(H₀)` be an appearance of `J`
in `G`, such that if `L(H₀)` is degenerate, then `H₀ = J = K₃,₃` and no `J`-enlargement
appears in `Ḡ`.  Then either `G = L(H₀)`, or `H₀ ≠ K₃,₃` and `G` admits a proper 2-join, or
`G` admits a balanced skew partition."*

Transcription notes.

* The side condition *"`H₀ ≠ K₃,₃` and"* on the second alternative is **new in the published
  version** (the arXiv v1 draft had only *"`G` admits a 2-join"*) and is mathematically
  essential — it is exactly what makes the published 5.2 have no 2-join outcome.  It is
  transcribed as a conjunct of that alternative.
* *"`G = L(H₀)`"* is `Nonempty (G ≃g L(H₀))`: under the equality convention of printed p. 20
  the appearance `L(H₀)` *is* the induced subgraph `G|K₀`, so `G = L(H₀)` says that this
  induced subgraph is all of `G`.
* *"`H₀ = J = K₃,₃`"* is the conjunction `H₀ ≅ K₃,₃` and `J ≅ K₃,₃`. -/
theorem thm_5_4 (G : SimpleGraph V) (hG : Berge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (hnoenl : ¬ ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')),
      IsJEnlargement J J' ∧
      ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (n : ℕ) (H₀ : SimpleGraph (Fin n)) (K₀ : Set V)
    (happ : IsAppearance G J H₀ K₀)
    (hdeg : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')), IsJEnlargement J J' ∧ Appears Gᶜ J') :
    Nonempty (G ≃g H₀.lineGraph) ∨
    (¬ Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ AdmitsProper2Join G) ∨
    AdmitsBalancedSkewPartition G := by
  -- The paper restates 5.4 as 8.6 and proves it there ("This proves 5.4.").  8.6 is
  -- transcribed with `J` over an arbitrary finite vertex type; instantiate at `Fin m`.
  exact _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S08.SPGT.thm_8_6 (U := Fin m) G hG J hJ hnoenl n H₀ K₀
    happ hdeg


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S05
