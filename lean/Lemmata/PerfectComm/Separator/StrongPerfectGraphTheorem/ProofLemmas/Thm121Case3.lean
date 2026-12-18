-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Staircases
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case1
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121MinorCriteria
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case3Link
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case3RightDiagonal
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.PathBasics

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
# 12.1, case (3) of the printed proof

PAPER (printed p. 69): *"(3) If `v` is adjacent to `a₀` and not to `b₀` then the theorem holds.*

*For we may assume `v` has a neighbour in `V(S)`.  If `v` has a neighbour in `R₀*`, then by 11.2
it is either `B`-complete (when it is right-diagonal and the claim follows from (1)) or a
left-star (when statement 3 holds).  So we may assume it has no neighbour in `R₀*`.  We may
assume it has a neighbour in `B ∪ C`, for otherwise it is minor and statement 1 of the theorem
holds; let `a₁`-`R₁`-`b₁`, `a₂`-`R₂`-`b₂` be a step such that `v` has a neighbour in `R₁ \ a₁`,
and in addition such that `v` is not adjacent to `b₂` if possible.  By 10.4, `v` has a neighbour
in `R₂`.  If `a₂` is its only neighbour in `R₂`, then the strip `S' = (A ∪ {v}, C, B)` is
step-connected, since `v`-`R`-`b₁`, `a₂`-`R₂`-`b₂` is an `S'`-step where `R` is the path from
`v` to `b₁` with interior in `R₁ \ a₁`; and since `v` is adjacent to `a₀` and has no other
neighbours in `R₀`, this is contrary to the maximality of the staircase.  So `v` has a neighbour
in `R₂ \ a₂`; and hence `v` can be linked onto the triangle `{b₀, b₁, b₂}` via
`v`-`a₀`-`R₀`-`b₀`, and for `i = 1, 2`, the path from `v` to `bᵢ` with interior in `Rᵢ \ aᵢ`.  By
2.4 it follows that `v` is adjacent to both `b₁, b₂`; and hence from our choice of the step
`R₁, R₂`, and since the strip is step-connected, it follows that `v` is right-diagonal, and the
claim follows from (1).  This proves (3)."*

The results cited are 11.2, 10.4, 2.4, the maximality of the staircase, and case (1)
(`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case1`).

The mirror-image case — `v` adjacent to `b₀` and not to `a₀` — is what the paper's closing
sentence *"But (2)-(4) cover all the possibilities, **up to symmetry**"* refers to; it is
obtained from this one by the exchange formalized in
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Symmetry`.

The proof follows the printed case split.  The case where `v` has a neighbour in `R₀*` is
`Thm121Case3Link`, and the main stretch, which ends with `v` right-diagonal, is
`Thm121Case3RightDiagonal`.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case3

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Staircases Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Staircases.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT

/-- **12.1 (3)**: *"If `v` is adjacent to `a₀` and not to `b₀` then the theorem holds."* -/
theorem thm121Case3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀) :
    (MinorForStaircase G A C B a₀ R₀ b₀ v ∧
        (IsLeftStar G A C B v ∨ ¬ SPGT.VertexComplete G v A) ∧
        (IsRightStar G A C B v ∨ ¬ SPGT.VertexComplete G v B)) ∨
      (MajorForStaircase G A C B a₀ R₀ b₀ v ∧
        (LeftDiagonal G A C B a₀ R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ b₀ v ∨
          CentralForStaircase G A C B a₀ R₀ b₀ v)) ∨
      ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
        (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)) := by
  have hS : StepConnected G A C B := hK.1.1
  have hban : IsBanister G A C B a₀ R₀ b₀ := hK.1.2.1
  have hlen : 3 ≤ SPGT.pathLength R₀ := hK.1.2.2
  by_cases hVS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x
  · by_cases hR0 : ∃ x ∈ SPGT.interior R₀, G.Adj v x
    · -- PAPER: *"If `v` has a neighbour in `R₀*`, then by 11.2 it is either `B`-complete … or a
      -- left-star …"*
      rcases Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case3Link.thm121Case3Link G hG hK4 A C B a₀ b₀ R₀ hS hban hlen v hv hVS ha hb hR0 with hBc | hls
      · -- *"… `B`-complete (when it is right-diagonal and the claim follows from (1))"*
        refine Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case1.thm121Case1 G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK v hv (Or.inr ⟨hv, ?_⟩)
        rintro x (hx | hx)
        · exact hBc x hx
        · have hx' : x = a₀ := hx
          rw [hx']; exact ha
      · -- *"… or a left-star (when statement 3 holds)"*
        obtain ⟨x, hxint, hvx⟩ := hR0
        exact Or.inr (Or.inr (Or.inl ⟨hls, x,
          Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.PathBasics.interior_subset hxint,
          ((Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.PathBasics.mem_interior_iff_of_pathFrom hban.1).mp hxint).2.1,
          hvx⟩))
    · by_cases hBC : ∃ x ∈ B ∪ C, G.Adj v x
      · -- PAPER: the main stretch of case (3) — *"it follows that `v` is right-diagonal, and the
        -- claim follows from (1)"*
        exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case1.thm121Case1 G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK v hv (Or.inr (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case3RightDiagonal.thm121Case3RightDiagonal G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK v hv ha hb (by push Not at hR0; exact hR0) hBC))
      · -- PAPER: *"We may assume it has a neighbour in `B ∪ C`, for otherwise it is minor and
        -- statement 1 of the theorem holds"*
        exact Or.inl (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121MinorCriteria.thm121AltOneOfNoNeighbourInBC G A C B a₀ b₀ R₀ hS hban v hv (by push Not at hBC; exact hBC) (by push Not at hR0; exact hR0) hb)
  · -- PAPER: *"For we may assume `v` has a neighbour in `V(S)`."*
    exact Or.inl (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121MinorCriteria.thm121AltOneOfNoStripNeighbour G A C B a₀ b₀ R₀ hS v hv (by push Not at hVS; exact hVS))

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm121Case3
