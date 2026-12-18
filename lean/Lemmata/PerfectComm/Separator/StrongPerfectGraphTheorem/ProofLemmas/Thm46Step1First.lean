-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.SkewTools
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BalancedRestrictNonComplete
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S04.Thm_4_2
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S04.Thm_4_3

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
set_option maxHeartbeats 1000000

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm46Step1First

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.SkewTools Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.SkewTools.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-  Statement (1) of the proof of **4.6**, first half: the distinguished component `A₁`
    of `A` is balanced with respect to the kernel `W`.  -/
theorem balanced_first {G : SimpleGraph V} (hG : Berge G) {A B W A₁ : Set V}
    (hAB : IsSkewPartition G A B) (hWB : W ⊆ B) (hA₁ : IsComponent G A A₁)
    (hpath : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ SPGT.interior p, x ∈ A) ∧
        Even (pathLength p))
    (hantipath : ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v →
      (∃ w ∈ W, ¬ G.Adj u w) → (∃ w ∈ W, ¬ G.Adj v w) →
      ∃ p : List V, IsAntipathFrom G p u v ∧ (∀ x ∈ SPGT.interior p, x ∈ B) ∧
        Even (pathLength p))
    (hcon : ¬ AdmitsBalancedSkewPartition G) :
    SPGT.Balanced G A₁ W := by
  classical
  have hnl : ¬ IsLooseSkewPartition G A B := by
    intro hloose
    exact hcon (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S04.SPGT.thm_4_2 G hG ⟨A, B, hloose⟩)
  apply Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BalancedRestrictNonComplete.balanced_of_notComplete
  constructor
  · intro u v p hu hv huv hp hint hodd
    have hunbr : ∃ x ∈ A₁, G.Adj u x := by
      by_contra hn
      push Not at hn
      exact hnl ⟨hAB, Or.inl ⟨u, hWB hu, A₁, hA₁, hn⟩⟩
    have hvnbr : ∃ x ∈ A₁, G.Adj v x := by
      by_contra hn
      push Not at hn
      exact hnl ⟨hAB, Or.inl ⟨v, hWB hv, A₁, hA₁, hn⟩⟩
    obtain ⟨p', hp', hp'int, hp'even⟩ := hpath u hu v hv huv hunbr hvnbr
    exact hcon (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S04.SPGT.thm_4_3 G hG A B hAB
      (Or.inl ⟨u, v, p, p', hWB hu, hWB hv, hp,
        (fun x hx => hA₁.1 (hint x hx).1), hodd, hp', hp'int, hp'even⟩)).2
  · intro u v p hu hv huv hp hint hodd
    have hunon : ∃ w ∈ W, ¬ G.Adj u w := by
      simp only [VertexComplete, not_forall] at hu
      obtain ⟨w, hw, hn⟩ := hu.2
      exact ⟨w, hw, hn⟩
    have hvnon : ∃ w ∈ W, ¬ G.Adj v w := by
      simp only [VertexComplete, not_forall] at hv
      obtain ⟨w, hw, hn⟩ := hv.2
      exact ⟨w, hw, hn⟩
    obtain ⟨p', hp', hp'int, hp'even⟩ :=
      hantipath u hu.1 v hv.1 huv hunon hvnon
    exact hcon (Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S04.SPGT.thm_4_3 G hG A B hAB
      (Or.inr ⟨u, v, p, p', hA₁.1 hu.1, hA₁.1 hv.1, hp,
        (fun x hx => hWB (hint x hx)), hodd, hp', hp'int, hp'even⟩)).2

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm46Step1First
