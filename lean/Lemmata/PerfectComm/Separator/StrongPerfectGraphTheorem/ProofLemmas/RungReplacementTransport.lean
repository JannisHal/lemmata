-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Setup
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.AppearanceVertexTypeTransport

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
# Moving the labelled data of an appearance along an isomorphism of the subdivision

This is a step of the rung replacement in the proof of 7.5 that
`Lemmata.PerfectComm.Separator.Thm75Claim2Transport` does not already provide: the cliques `Nv` of an appearance transport
along an isomorphism `χ` of the underlying subdivision.  The final step of the construction
builds `H'` on a sum type and must present it on `Fin m`, and the labelled output of 7.5(2)
consists precisely of clique equations, so they have to travel with the graph.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.RungReplacementTransport

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Setup

variable {V α β : Type*}

/-- The clique `Nv` of an appearance is unchanged when the subdivision is renamed. -/
theorem nset_map {A : SimpleGraph α} {B : SimpleGraph β} (χ : A ≃g B)
    {G : SimpleGraph V} {K : Set V} (φ : A.lineGraph ≃g G.induce K) (z : α) :
    NSet G B K ((Lemmata.PerfectComm.Separator.Thm75Claim2Transport.lineGraphIso χ).symm.trans φ) (χ z) = NSet G A K φ z := by
  ext x
  constructor
  · rintro ⟨e', he', hinc, rfl⟩
    have heA : Sym2.map χ.symm e' ∈ A.edgeSet :=
      Lemmata.PerfectComm.Separator.Thm75Claim2Transport.map_mem_edgeSet χ.symm e' he'
    have hmap : Sym2.map χ (Sym2.map χ.symm e') = e' := Lemmata.PerfectComm.Separator.Thm75Claim2Transport.sym2_map_symm' χ e'
    have hinc' : Sym2.map χ.symm e' ∈ incidentEdges A z := by
      rw [← Lemmata.PerfectComm.Separator.Thm75Claim2Transport.mem_incidentEdges_map χ z, hmap]
      exact hinc
    refine ⟨Sym2.map χ.symm e', heA, hinc', ?_⟩
    have hb := Lemmata.PerfectComm.Separator.Thm75Claim2Transport.phi_bridge χ φ (Sym2.map χ.symm e') heA
    rw [show (⟨Sym2.map χ (Sym2.map χ.symm e'),
      Lemmata.PerfectComm.Separator.Thm75Claim2Transport.map_mem_edgeSet χ (Sym2.map χ.symm e') heA⟩ : B.edgeSet)
        = ⟨e', he'⟩ from Subtype.ext hmap] at hb
    exact hb.symm
  · rintro ⟨e, he, hinc, rfl⟩
    refine ⟨Sym2.map χ e, Lemmata.PerfectComm.Separator.Thm75Claim2Transport.map_mem_edgeSet χ e he,
      (Lemmata.PerfectComm.Separator.Thm75Claim2Transport.mem_incidentEdges_map χ z e).mpr hinc, ?_⟩
    exact (Lemmata.PerfectComm.Separator.Thm75Claim2Transport.phi_bridge χ φ e he).symm

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.RungReplacementTransport
