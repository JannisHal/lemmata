-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
/-  One numbered statement of the paper per module.  The module docstring below describes the
    whole of Section 1.  This module holds `thm_E7_lovasz_replication`;
    `thm_1_2` is in `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem`, and the others are in the sibling
    modules of `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem/Statements/S01`. -/

module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Replication
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ColorClassHitsAllMaximumCliques
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StableMaximumCliqueTransversalsImplyPerfect
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ReplicateInduceWithoutNewIso
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ReplicateInduceOnlyNewIso
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ReplicateBothTwinsCliqueBounds
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ReplicateBothTwinsUnchangedTransversal
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport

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
# The Strong Perfect Graph Theorem — Section 1

The numbered results of Section 1 of Chudnovsky, Robertson, Seymour and Thomas,
*The Strong Perfect Graph Theorem* (June 20 2002 / revised July 19 2005,
printed pages 1–4), together with the external results that the paper's deduction of
**1.2** from **1.3** relies on, and the two external results used inside its proof of
**1.5**.

The centrepiece is `thm_1_2`: *a graph is perfect if and only if it is Berge.*

Contents, in the order printed in the paper:

* `thm_1_1` — Lovász [16]: the complement of every perfect graph is perfect;
* `thm_1_2` — **the Strong Perfect Graph Theorem**;
* `thm_1_3` — the structure theorem for Berge graphs (the contents of sections 2–24);
* `thm_1_5` — no minimum imperfect graph admits a balanced skew partition;

and the external ingredients of the proof of 1.2, printed page 4:

* `thm_E2_no_proper_2_join_in_minimum_imperfect` — Cornuéjols and Cunningham [13];
* `thm_E3_no_proper_homogeneous_pair_in_minimum_imperfect` — Chvátal and Sbihi [7];
* `thm_E4_basic_implies_perfect` — König [15], Lovász [16], and "the reader";
* `thm_E5_perfect_implies_berge`;

and the two external ingredients of the proof of 1.5, printed pages 3–4:

* `thm_E6_no_star_cutset_in_minimum_imperfect` — Chvátal [6];
* `thm_E7_lovasz_replication` — Lovász [16].

Every definition used below is imported: `Berge`, `IsPerfect`, `MinimumImperfect` from
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core`; `AdmitsProper2Join`, `AdmitsProperHomogeneousPair`,
`AdmitsBalancedSkewPartition`, `AdmitsStarCutset` from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions`;
`IsBasic` from `Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses`; `replicateVertex` from
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Replication`.  Nothing is restated here.

Ambient conventions: all graphs of the paper are finite and simple, so the vertex type
carries `[Fintype V]` (and `[DecidableEq V]`); the paper's `Ḡ` is Mathlib's `Gᶜ`.
-/

@[expose] public section

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Replication
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **E7**, the replication lemma of Lovász [16]; used inside the proof of 1.5.

PAPER (printed p. 4, in the proof of claim (2) of 1.5): *"a theorem of Lovász [16] shows
that replicating a vertex of a perfect graph makes another perfect graph; so if we replace
`z` by a set `Z` of `t − s` vertices all complete to `B₁` and to each other, and with no
other neighbours in `Aᵢ ∪ B`, then the graph we make is perfect."*

`replicateVertex G v` is the graph obtained from `G` by adding one new vertex adjacent to
`v` and to all the neighbours of `v`. -/
theorem thm_E7_lovasz_replication (G : SimpleGraph V) (v : V) (hG : SPGT.IsPerfect G) :
    SPGT.IsPerfect (SPGT.replicateVertex G v) := by
  classical
  apply Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StableMaximumCliqueTransversalsImplyPerfect
  intro X hX
  obtain ⟨x⟩ := hX
  by_cases hw : Sum.inr () ∈ X
  · by_cases hv : Sum.inl v ∈ X
    · let A : Set V := {a : V | Sum.inl a ∈ X}
      let H0 : SimpleGraph A := G.induce A
      let H : SimpleGraph X := (SPGT.replicateVertex G v).induce X
      have hchi0 : H0.chromaticNumber = (H0.cliqueNum : ℕ∞) := hG A
      have hbounds : H0.cliqueNum ≤ H.cliqueNum ∧
          H.cliqueNum ≤ H0.cliqueNum + 1 ∧
            (H.cliqueNum = H0.cliqueNum + 1 →
              ∀ Q : Finset X, H.IsClique (↑Q : Set X) →
                Q.card = H.cliqueNum →
                  (⟨Sum.inl v, hv⟩ : X) ∈ Q ∧ (⟨Sum.inr (), hw⟩ : X) ∈ Q) := by
        simpa [A, H0, H] using
          (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ReplicateBothTwinsCliqueBounds G v X hv hw)
      have hcases : H.cliqueNum = H0.cliqueNum ∨ H.cliqueNum = H0.cliqueNum + 1 := by
        omega
      rcases hcases with hsame | hmore
      · simpa [A, H0, H] using
          (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ReplicateBothTwinsUnchangedTransversal
            G v X hv hw hchi0 hsame)
      · refine ⟨{⟨Sum.inr (), hw⟩}, ?_, ?_⟩
        · simp [H]
        · intro Q hQ hcard
          have htwins := hbounds.2.2 hmore Q (by simpa [H] using hQ)
            (by simpa [H] using hcard)
          exact ⟨⟨Sum.inr (), hw⟩, htwins.2, by simp⟩
    · obtain ⟨e, -, -⟩ :=
        Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ReplicateInduceOnlyNewIso G v X hw hv
      have hchi : ((SPGT.replicateVertex G v).induce X).chromaticNumber =
          (((SPGT.replicateVertex G v).induce X).cliqueNum : ℕ∞) := by
        rw [Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport.chromaticNumber_iso e,
          Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport.cliqueNum_iso e]
        exact hG (insert v {a : V | Sum.inl a ∈ X})
      obtain ⟨S, -, hS, hmeet⟩ :=
        Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ColorClassHitsAllMaximumCliques
          ((SPGT.replicateVertex G v).induce X) x hchi
      exact ⟨S, hS, hmeet⟩
  · obtain ⟨e, -⟩ :=
      Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ReplicateInduceWithoutNewIso G v X hw
    have hchi : ((SPGT.replicateVertex G v).induce X).chromaticNumber =
        (((SPGT.replicateVertex G v).induce X).cliqueNum : ℕ∞) := by
      rw [Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport.chromaticNumber_iso e,
        Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport.cliqueNum_iso e]
      exact hG {a : V | Sum.inl a ∈ X}
    obtain ⟨S, -, hS, hmeet⟩ :=
      Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ColorClassHitsAllMaximumCliques
        ((SPGT.replicateVertex G v).induce X) x hchi
    exact ⟨S, hS, hmeet⟩


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem
