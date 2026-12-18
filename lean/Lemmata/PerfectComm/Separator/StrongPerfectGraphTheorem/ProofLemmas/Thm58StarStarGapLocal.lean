-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm58StarStarBasics
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm57EndgameConnectivity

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
# Locality from a common end

The proof of 5.8 (3) applies 5.6, whose last hypothesis is *"no vertex of `V(H)` is incident
with all edges in `A₁ ∪ A₂`"*.  The paper justifies it in one clause: *"Since `X = A₁ ∪ A₂` is
not local, there is no `w ∈ V(J)` with `A₁ ∪ A₂ ⊆ N_w`."*  The step that is left implicit is
that a common end which is *not* a branch-vertex is just as good: such a vertex is internal to
a branch, and then every edge at it is an edge of that branch, so the set is local for the
second reason in the definition.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm58StarStarGapLocal

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- PAPER, proof of 5.8 (3), printed p. 26: *"Since `X = A₁ ∪ A₂` is not local, there is no
`w ∈ V(J)` with `A₁ ∪ A₂ ⊆ N_w`."*  A set of edges of `H` with a common end is local. -/
theorem local_of_common_vertex {m : ℕ} {J : SimpleGraph (Fin m)} {H : SimpleGraph W}
    (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {X : Set (Sym2 W)} {w : W} (hX : X ⊆ incidentEdges H w) :
    LocalForLineGraph H X := by
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdeg := SubdivisionCounting.three_le_degree_of_three_connected J hJ
  have hrange : Set.range ι ⊆ branchVertices H :=
    SubdivisionCounting.range_subset_branchVertices hι htrack hlen hdisj hnew hdeg
  have hbrange : branchVertices H ⊆ Set.range ι :=
    SubdivisionCounting.branchVertices_subset_range htrack hrev hdisj hcover hedges
  rcases hcover w with ⟨u, rfl⟩ | ⟨u, v, huv, hwint⟩
  · exact Or.inl ⟨ι u, hrange ⟨u, rfl⟩, hX⟩
  · have hbranch : IsBranch H (T u v) := by
      apply Thm82BranchDelta.isBranch_of_ends_branch (htrack u v huv)
      · exact fun hc => huv.ne (hι hc)
      · intro z hz hzb
        exact hnew u v huv z hz (hbrange hzb)
      · exact hrange ⟨u, rfl⟩
      · exact hrange ⟨v, rfl⟩
    obtain ⟨j, hj, hjw⟩ := (SubdivisionCounting.mem_trackInterior_iff (T u v) w).mp hwint
    refine Or.inr ⟨T u v, hbranch, ?_⟩
    have hsub' : incidentEdges H ((T u v)[j + 1]'(by omega)) ⊆ trackEdges (T u v) :=
      Thm57Claim2Structure.incidentEdges_internal_subset hbranch (by omega) (by omega)
    rw [hjw] at hsub'
    exact hX.trans hsub'

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm58StarStarGapLocal
