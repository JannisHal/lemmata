-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm57Setup
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm57Claim1Konig
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SubdivisionCounting
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm82BranchDelta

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
# 5.7, printed claim (1)

PAPER (printed p. 22):

> **(1) We may assume that there are two disjoint edges in `X`.**
>
> For if not, then by König's theorem, there is a vertex of `H` incident with every edge in
> `X`, and then one of statements 2,3 of the theorem hold.  This proves (1).

So the lemma below is the contrapositive: *if no two edges of `X` are disjoint, then
alternative 2 or alternative 3 of 5.7 holds.*  (Alternatives 2 and 3 together are exactly
`Appearances.LocalForLineGraph H X`.)

The `X = ∅` corner is covered by alternative 2: `H` is cyclically 3-connected, hence a
subdivision of a 3-connected `J`, hence has a branch-vertex, and `∅ ⊆ δ(b)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm57Claim1

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm57Setup

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **5.7 (1)** — if `X` contains no two disjoint edges then 5.7's alternative 2 or 3 holds. -/
theorem thm57Claim1 (H : SimpleGraph W) (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (hno : ¬ TwoDisjointEdges H X) :
    Stmt57_2 H X ∨ Stmt57_3 H X := by
  classical
  by_cases hX : X.Nonempty
  · have hmeet : ∀ e ∈ X, ∀ f ∈ X, ¬ DisjointEdges e f := by
      intro e he f hf hdisj
      exact hno ⟨e, he, f, hf, hdisj⟩
    obtain ⟨b, hb⟩ :=
      Thm57Claim1Konig.exists_common_vertex hbip X hXE hX hmeet
    obtain ⟨n, J, hJ, ι, T, hι, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ := hc3
    have hdeg : ∀ u : Fin n, 3 ≤ (J.neighborSet u).ncard := fun u ↦
      SubdivisionCounting.three_le_degree_of_three_connected J hJ u
    have hbv₁ : Set.range ι ⊆ branchVertices H :=
      SubdivisionCounting.range_subset_branchVertices hι htrack hlen hdisjint hnew hdeg
    have hbv₂ : branchVertices H ⊆ Set.range ι :=
      SubdivisionCounting.branchVertices_subset_range htrack hrev hdisjint hcover hedges
    by_cases hbBV : b ∈ branchVertices H
    · exact Or.inl ⟨b, hbBV, fun e he ↦ ⟨hXE he, hb e he⟩⟩
    · rcases hcover b with ⟨u, rfl⟩ | ⟨u, v, huv, hbint⟩
      · exact absurd (hbv₁ ⟨u, rfl⟩) hbBV
      · right
        have hTint : ∀ w ∈ trackInterior (T u v), w ∉ branchVertices H := by
          intro w hw hwbv
          exact hnew u v huv w hw (hbv₂ hwbv)
        have hbranch : IsBranch H (T u v) :=
          Thm82BranchDelta.isBranch_of_ends_branch (htrack u v huv)
            (fun h ↦ huv.ne (hι h)) hTint (hbv₁ ⟨u, rfl⟩) (hbv₁ ⟨v, rfl⟩)
        refine ⟨T u v, hbranch, ?_⟩
        intro e he
        exact Thm57Claim1Konig.incidentEdges_subset_trackEdges hrev hdisjint hedges huv hbint
          ⟨hXE he, hb e he⟩
  · obtain ⟨n, J, hJ, ι, T, hι, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ := hc3
    have hdeg : ∀ u : Fin n, 3 ≤ (J.neighborSet u).ncard := fun u ↦
      SubdivisionCounting.three_le_degree_of_three_connected J hJ u
    have hn : 3 < n := by simpa using hJ.1
    left
    refine ⟨ι ⟨0, by omega⟩, ?_, ?_⟩
    · exact SubdivisionCounting.range_subset_branchVertices hι htrack hlen hdisjint hnew hdeg
        ⟨⟨0, by omega⟩, rfl⟩
    · intro e he
      exact absurd ⟨e, he⟩ hX

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm57Claim1
