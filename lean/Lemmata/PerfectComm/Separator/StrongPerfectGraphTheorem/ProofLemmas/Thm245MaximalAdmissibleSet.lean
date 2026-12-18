-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Thm245MaximalAdmissibleSet

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT

theorem thm245MaximalAdmissibleSet
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Set V) (p : List V) (p₁ z : V)
    (hX : AnticonnectedSet G X)
    (hXY : Disjoint X Y) (hcomp : Complete G X Y)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hzX : z ∉ X) (hzcomp : VertexComplete G z (X ∪ Y)) :
    ∃ S : Set V,
      AnticonnectedSet G S ∧
      Disjoint S Y ∧ Complete G S Y ∧
      (∀ w ∈ p, w ∉ S ∪ Y) ∧
      (∀ w ∈ p, (VertexComplete G w S ↔ w = p₁)) ∧
      z ∉ S ∧ VertexComplete G z (S ∪ Y) ∧
      ∀ T : Set V, S ⊆ T →
        AnticonnectedSet G T →
        Disjoint T Y → Complete G T Y →
        (∀ w ∈ p, w ∉ T ∪ Y) →
        (∀ w ∈ p, (VertexComplete G w T ↔ w = p₁)) →
        z ∉ T → VertexComplete G z (T ∪ Y) →
        T = S := by
  classical
  let admissible : Set (Set V) :=
    {S |
      AnticonnectedSet G S ∧
      Disjoint S Y ∧ Complete G S Y ∧
      (∀ w ∈ p, w ∉ S ∪ Y) ∧
      (∀ w ∈ p, (VertexComplete G w S ↔ w = p₁)) ∧
      z ∉ S ∧ VertexComplete G z (S ∪ Y)}
  have hXmem : X ∈ admissible := by
    exact ⟨hX, hXY, hcomp, hpXY, hXuniq, hzX, hzcomp⟩
  obtain ⟨S, hXS, hmax⟩ :=
    Set.Finite.exists_le_maximal (Set.toFinite admissible) hXmem
  rcases hmax.1 with ⟨hSanti, hSY, hScomp, hpS, hSuniq, hzS, hzScomp⟩
  refine ⟨S, hSanti, hSY, hScomp, hpS, hSuniq, hzS, hzScomp, ?_⟩
  intro T hST hTanti hTY hTcomp hpT hTuniq hzT hzTcomp
  have hTmem : T ∈ admissible :=
    ⟨hTanti, hTY, hTcomp, hpT, hTuniq, hzT, hzTcomp⟩
  exact Set.Subset.antisymm (hmax.2 hTmem hST) hST

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Thm245MaximalAdmissibleSet
