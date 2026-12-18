-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.IsoTransport
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HoleBasics
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S01.Thm_E5_perfect_implies_berge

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
# Minimality: every smaller Berge graph is perfect

A step of the proof of 1.5.  `MinimumImperfect G` says that `G` is a counterexample
to *"perfect iff Berge"* on as few vertices as possible, the minimality being
expressed over `SimpleGraph (Fin n)`.  Unpacking it into the form the proof actually
uses takes two steps, and both are recorded here.

* `isPerfect_of_berge_of_card_lt` quantifies over an **arbitrary** finite vertex type
  `W`, because the proof of claim (2) of 1.5 applies it to `H`, a graph on a subtype of `V ⊕ Unit`.  This is
  exactly the transport that the `Fin n` form of `MinimumImperfect` demands, and it
  is why the proof needs `IsoTransport.exists_iso_fin`, `not_perfect_iff_berge_iso`,
  `berge_iso` and `isPerfect_iso`.
* `isPerfect_induce_of_ne_univ` is the special case for a *proper* induced subgraph
  of `G` itself; it additionally uses that `G` is Berge (from
  `IsoTransport.minimumImperfect_berge`, which uses the theorem
  `thm_E5_perfect_implies_berge`), `HoleBasics.berge_induce`, and `Fintype.card ↥X < Fintype.card V` for a
  proper subset `X`.

Used at §5.2 (for `H`) and at §6 (for `G|C` and `G|D`).
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SmallerBergeGraphIsPerfect

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas

/-- **(i)** If `G` is minimum imperfect, then every Berge graph on strictly fewer
vertices — on any finite vertex type whatsoever — is perfect. -/
theorem isPerfect_of_berge_of_card_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) {W : Type*} [Fintype W] (K : SimpleGraph W)
    (hK : Berge K) (hcard : Fintype.card W < Fintype.card V) :
    IsPerfect K := by
  by_contra hnp
  -- `K` would be a counterexample to 1.2 on fewer vertices than `G`
  have hctr : ¬ (IsPerfect K ↔ Berge K) := fun hiff => hnp (hiff.mpr hK)
  obtain ⟨H, ⟨e⟩⟩ := IsoTransport.exists_iso_fin K
  have hH : ¬ (IsPerfect H ↔ Berge H) := (IsoTransport.not_perfect_iff_berge_iso e).mp hctr
  exact absurd (hG.2 (Fintype.card W) H hH) (by omega)

/-- **(ii)** If `G` is minimum imperfect, then every *proper* induced subgraph of `G`
is perfect. -/
theorem isPerfect_induce_of_ne_univ {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) {X : Set V} (hX : X ≠ Set.univ) :
    IsPerfect (G.induce X) := by
  classical
  -- `G` is Berge, hence so is every induced subgraph
  have hBG : Berge G :=
    IsoTransport.minimumImperfect_berge hG
      (fun hp => Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem.SPGT.thm_E5_perfect_implies_berge G hp)
  have hBX : Berge (G.induce X) := HoleBasics.berge_induce hBG X
  -- `X` is a proper subset, so `|X| < |V|`
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ X := by
    by_contra h
    push Not at h
    exact hX (Set.eq_univ_of_forall h)
  have hcard : Fintype.card ↥X < Fintype.card V := Fintype.card_subtype_lt (p := (· ∈ X)) hv
  exact isPerfect_of_berge_of_card_lt hG _ hBX hcard

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SmallerBergeGraphIsPerfect
