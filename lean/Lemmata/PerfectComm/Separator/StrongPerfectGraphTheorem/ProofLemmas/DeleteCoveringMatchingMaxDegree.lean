-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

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
set_option linter.unusedSectionVars false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas

/-- Deleting a matching that covers every maximum-degree vertex lowers the
maximum degree by one. -/
theorem DeleteCoveringMatchingMaxDegree
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (M : G.Subgraph)
    (hM : M.IsMatching)
    (hcover : ∀ v : W, G.degree v = G.maxDegree → v ∈ M.verts) :
    letI : DecidablePred (· ∈ M.edgeSet) := Classical.decPred _
    (G.deleteEdges M.edgeSet).maxDegree ≤ G.maxDegree - 1 := by
  classical
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hsub : (G.deleteEdges M.edgeSet).neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw ⊢
    exact hw.1
  have hle : (G.deleteEdges M.edgeSet).degree v ≤ G.degree v := Finset.card_le_card hsub
  have hmax : G.degree v ≤ G.maxDegree := SimpleGraph.degree_le_maxDegree G v
  by_cases hv : G.degree v = G.maxDegree
  · obtain ⟨w, hw, -⟩ := hM (hcover v hv)
    have hwmem : w ∈ G.neighborFinset v := by
      simp only [SimpleGraph.mem_neighborFinset]
      exact M.adj_sub hw
    have hwnot : w ∉ (G.deleteEdges M.edgeSet).neighborFinset v := by
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, not_and, not_not]
      intro _
      exact (SimpleGraph.Subgraph.mem_edgeSet).2 hw
    have hssub : (G.deleteEdges M.edgeSet).neighborFinset v ⊂ G.neighborFinset v :=
      ⟨hsub, fun h => hwnot (h hwmem)⟩
    have hlt : (G.deleteEdges M.edgeSet).degree v < G.degree v := Finset.card_lt_card hssub
    omega
  · omega

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
