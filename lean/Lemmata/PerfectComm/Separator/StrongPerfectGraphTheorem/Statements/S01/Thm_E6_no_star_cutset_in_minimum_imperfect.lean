-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Replication
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DisconnectedSetAnticompleteSplit
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StarSeparationStableMaximumCliqueTransversal
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StableTransversalWithPerfectRemainderColorable
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SmallerBergeGraphIsPerfect
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.MinimumImperfectNotCliqueNumColorable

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

set_option linter.unusedSectionVars false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Replication
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **E6**, due to Chvátal [6]; used inside the proof of 1.5. -/
theorem thm_E6_no_star_cutset_in_minimum_imperfect
    (G : SimpleGraph V) (hG : SPGT.MinimumImperfect G) :
    ¬ SPGT.AdmitsStarCutset G := by
  classical
  -- §0: unpack the star cutset.
  rintro ⟨A, B, ⟨hAB, hABdisj, hAconn, -⟩, v, hvB, hvcomplete⟩
  -- §1: the disconnected side splits into two nonempty anticomplete parts.
  obtain ⟨X, Y, hXne, hYne, hXYdisj, hXYA, hXYanti⟩ :=
    _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DisconnectedSetAnticompleteSplit G A hAconn
  -- §2: both `X ∪ B` and `Y ∪ B` are proper subsets of `V(G)`, hence perfect.
  have hXB : X ∪ B ≠ Set.univ := by
    obtain ⟨y, hyY⟩ := hYne
    have hyX : y ∉ X := fun h => Set.disjoint_left.mp hXYdisj h hyY
    have hyA : y ∈ A := by rw [← hXYA]; exact Or.inr hyY
    have hyB : y ∉ B := fun h => Set.disjoint_left.mp hABdisj hyA h
    intro hEq
    have hmem : y ∈ X ∪ B := by rw [hEq]; trivial
    rcases (Set.mem_union y X B).mp hmem with h | h
    · exact hyX h
    · exact hyB h
  have hYB : Y ∪ B ≠ Set.univ := by
    obtain ⟨x, hxX⟩ := hXne
    have hxY : x ∉ Y := fun h => Set.disjoint_left.mp hXYdisj hxX h
    have hxA : x ∈ A := by rw [← hXYA]; exact Or.inl hxX
    have hxB : x ∉ B := fun h => Set.disjoint_left.mp hABdisj hxA h
    intro hEq
    have hmem : x ∈ Y ∪ B := by rw [hEq]; trivial
    rcases (Set.mem_union x Y B).mp hmem with h | h
    · exact hxY h
    · exact hxB h
  have hperfX :=
    _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SmallerBergeGraphIsPerfect.isPerfect_induce_of_ne_univ hG hXB
  have hperfY :=
    _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SmallerBergeGraphIsPerfect.isPerfect_induce_of_ne_univ hG hYB
  -- §§3-5: the two centre colour classes glue to a stable maximum-clique transversal.
  have hcover : (X ∪ Y) ∪ B = Set.univ := by rw [hXYA]; exact hAB
  obtain ⟨S, hvS, hSind, hShit⟩ :=
    _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StarSeparationStableMaximumCliqueTransversal
      G X Y B v hvB hcover hXYdisj hXYanti hvcomplete hperfX hperfY
  -- §6: delete `S`, colour the perfect remainder, and add one colour.
  have hScompl : (Sᶜ : Set V) ≠ Set.univ := by
    intro hEq
    have hmem : v ∈ (Sᶜ : Set V) := by rw [hEq]; trivial
    exact hmem hvS
  have hperfR :=
    _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SmallerBergeGraphIsPerfect.isPerfect_induce_of_ne_univ hG hScompl
  have hcolor : G.Colorable G.cliqueNum :=
    _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StableTransversalWithPerfectRemainderColorable
      G S ⟨v, hvS⟩ hSind hperfR hShit
  -- §7: contradiction with minimality.
  exact _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.MinimumImperfectNotCliqueNumColorable.not_colorable_cliqueNum
    hG hcolor

end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem
