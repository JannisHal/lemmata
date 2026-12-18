-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case2Finish
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case3Finish
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StaircaseLeftRightSymmetry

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
set_option maxHeartbeats 1000000

/-! # Case (4) of Theorem 12.5 by left--right symmetry -/

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case4

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Staircases Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Staircases.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Case (4), obtained from case (2) by exchanging the two strip ends and reversing both
the banister and the antipath. -/
theorem case4
    (G : SimpleGraph V) (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B a₀ R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ b₀ w)
    (hq₁ : LeftDiagonal G A C B a₀ R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ b₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ b₀ qk ∧
      ¬ LeftDiagonal G A C B a₀ R₀ b₀ qk)
    (hqa₀ : ¬ G.Adj q₁ a₀) (hqkb₀ : G.Adj qk b₀) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  have hKswap :=
    Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StaircaseLeftRightSymmetry.stronglyMaximalStaircase_swap.mp hK
  have hqrev : IsAntipathFrom G q.reverse qk q₁ :=
    Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.PathBasics.isPathFrom_reverse hq
  have hqintSwap : ∀ w ∈ interior q.reverse,
      LeftDiagonal G B C A b₀ R₀.reverse a₀ w ∧
        RightDiagonal G B C A b₀ R₀.reverse a₀ w := by
    intro w hw
    have ho := hqint w (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.PathBasics.mem_interior_reverse.mp hw)
    exact ⟨Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case3Finish.rightDiagonal_swap.mp ho.2,
      Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case3Finish.leftDiagonal_swap.mp ho.1⟩
  have hqkSwap : LeftDiagonal G B C A b₀ R₀.reverse a₀ qk ∧
      ¬ RightDiagonal G B C A b₀ R₀.reverse a₀ qk :=
    ⟨Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case3Finish.rightDiagonal_swap.mp hqk.1,
      fun h => hqk.2 (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case3Finish.leftDiagonal_swap.mpr h)⟩
  have hq₁Swap : RightDiagonal G B C A b₀ R₀.reverse a₀ q₁ ∧
      ¬ LeftDiagonal G B C A b₀ R₀.reverse a₀ q₁ :=
    ⟨Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case3Finish.leftDiagonal_swap.mp hq₁.1,
      fun h => hq₁.2 (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case3Finish.rightDiagonal_swap.mpr h)⟩
  have hs := Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case2Finish.case2 G hG hK4 hprism hbreaker
    B C A b₀ a₀ R₀.reverse hKswap q.reverse qk q₁ hqrev hqintSwap hqkSwap hq₁Swap
      hqkb₀ hqa₀
  exact ⟨Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StaircaseLeftRightSymmetry.isLeftStar_swap.mpr hs.2,
    Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StaircaseLeftRightSymmetry.isRightStar_swap.mpr hs.1⟩

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm125Case4
