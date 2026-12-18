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
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BipartitePerfect
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.LineGraphBipartitePerfect
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitPerfect
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitSelfComplementary
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S01.Thm_1_1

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

/-- **E4** — "every basic graph is perfect".  Bipartite: trivial.  Line graph of a
bipartite graph: König.  Double split: the reader.  Complements: Lovász' 1.1
(except for the double split case, which is self-complementary). -/
theorem thm_E4_basic_implies_perfect (G : SimpleGraph V) (hG : SPGT.IsBasic G) :
    SPGT.IsPerfect G := by
  classical
  -- perfection of the complement transfers back along `Gᶜᶜ = G` by 1.1 (Lovász).
  have hcompl : ∀ K : SimpleGraph V, Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT.IsPerfect Kᶜ →
      Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT.IsPerfect K := by
    intro K hK
    have h := _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem.SPGT.thm_1_1 Kᶜ hK
    simpa using h
  rcases hG with (hb | hl | hd) | (hb | hl | hd)
  -- `G` bipartite.
  · exact _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BipartitePerfect G hb
  -- `G` the line graph of a bipartite graph.
  · obtain ⟨n, H, hHbip, ⟨e⟩⟩ := hl
    exact (_root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport.isPerfect_iso e).mpr
      (_root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.LineGraphBipartitePerfect H hHbip)
  -- `G` a double split graph.
  · exact _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitPerfect G hd
  -- `Gᶜ` bipartite.
  · exact hcompl G (_root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.BipartitePerfect Gᶜ hb)
  -- `Gᶜ` the line graph of a bipartite graph.
  · obtain ⟨n, H, hHbip, ⟨e⟩⟩ := hl
    exact hcompl G ((_root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport.isPerfect_iso e).mpr
      (_root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.LineGraphBipartitePerfect H hHbip))
  -- `Gᶜ` a double split graph; then so is `Gᶜᶜ = G`, and no appeal to 1.1 is needed.
  · have hGd : Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses.SPGT.IsDoubleSplitGraph G := by
      have h := _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitSelfComplementary.isDoubleSplitGraph_compl hd
      simpa using h
    exact _root_.Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitPerfect G hGd

end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem
