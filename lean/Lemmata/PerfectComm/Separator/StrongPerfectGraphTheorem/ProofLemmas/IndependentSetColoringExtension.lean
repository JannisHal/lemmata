-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas

/-- Extends a coloring across an independent set by reserving one fresh color. -/
theorem IndependentSetColoringExtension
    {W : Type*} (K : SimpleGraph W) (Y R : Set W) (S : Set Y) {m : Nat}
    (hS : (K.induce Y).IsIndepSet S) (cR : (K.induce R).Coloring (Fin m))
    (lift : ∀ y : Y, y ∉ S → R)
    (hliftAdj : ∀ {a b : Y} (ha : a ∉ S) (hb : b ∉ S),
      (K.induce Y).Adj a b → (K.induce R).Adj (lift a ha) (lift b hb)) :
    (K.induce Y).Colorable (m + 1) := by
  classical
  refine ⟨SimpleGraph.Coloring.mk
    (fun y : Y =>
      if hy : y ∈ S then Fin.last m
      else Fin.castSucc (cR (lift y hy))) ?_⟩
  intro a b hab
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact ((hS ha hb hab.ne) hab).elim
    · rw [dif_pos ha, dif_neg hb]
      exact (Fin.castSucc_ne_last _).symm
  · by_cases hb : b ∈ S
    · rw [dif_neg ha, dif_pos hb]
      exact Fin.castSucc_ne_last _
    · rw [dif_neg ha, dif_neg hb]
      intro heq
      apply cR.valid (hliftAdj ha hb hab)
      exact Fin.castSucc_injective _ heq

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
