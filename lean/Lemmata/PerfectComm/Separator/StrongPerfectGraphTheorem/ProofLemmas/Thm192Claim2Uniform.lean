-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Setup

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
# *"Choose `Y` not satisfying the theorem, with `|Y|` minimum"* — the induction

PAPER (printed p. 118, opening of the proof of 19.2): *"If possible, choose `Y` not
satisfying the theorem, with `|Y|` minimum."*

The counterexample being chosen is a whole tuple: a graph, a frame in it, a wheel
system, and a hub `Y`.  Only `|Y|` is minimised, and nothing ties the graph down, so
the proof may use the theorem in any graph whatsoever as long as the hub is smaller.
Claim (2) does exactly that, in an induced subgraph of the graph at hand (see
`Thm192Claim2Localization.inductive_wheel_with_rim_in_A`).

Since an induced subgraph of an induced subgraph is again one, it is enough to run the
induction over all graphs at once, and to carry, along with the usual induction
hypothesis inside the fixed graph, the hypothesis `Thm192Setup.IHInduced` for its
induced subgraphs.  That is what `uniform_induction` below does; it replaces
`Thm192Setup.aux`, which fixed the graph and therefore could not feed claim (2).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Claim2Uniform

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Setup

universe u

/-- Strong induction on `|Y|`, uniformly over all graphs on types in one universe.

The `step` is the whole printed argument for one counterexample: it receives the
hypotheses of 19.2 together with both halves of the induction hypothesis — the theorem
for smaller hubs in the same graph, and `IHInduced`, the theorem for smaller hubs in
every induced subgraph. -/
theorem uniform_induction
    (step : ∀ (W : Type u) (instF : Fintype W) (instD : DecidableEq W) (G : SimpleGraph W)
      (z : W) (A₀ : Set W) (x : ℕ → W) (Y : Set W), InF7 G → IsFrame G z A₀ →
      IsWheelSystem G z A₀ x 2 → Hyp192 G z A₀ x Y →
      ((∀ Y' : Set W, Y'.ncard < Y.ncard → Hyp192 G z A₀ x Y' → Concl192 G z A₀ x Y') ∧
        IHInduced G Y.ncard) → Concl192 G z A₀ x Y) :
    ∀ (n : ℕ) (W : Type u) (instF : Fintype W) (instD : DecidableEq W) (G : SimpleGraph W)
      (z : W) (A₀ : Set W) (x : ℕ → W) (Y : Set W), InF7 G → IsFrame G z A₀ →
      IsWheelSystem G z A₀ x 2 → Y.ncard ≤ n → Hyp192 G z A₀ x Y →
      Concl192 G z A₀ x Y := by
  intro n
  induction n with
  | zero =>
      intro W iF iD G z A₀ x Y hG hfr hws hcard hHyp
      exfalso
      haveI := iF
      have hpos : 0 < Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr (Y_nonempty hHyp)
      omega
  | succ n ihn =>
      intro W iF iD G z A₀ x Y hG hfr hws hcard hHyp
      haveI := iF
      refine step W iF iD G z A₀ x Y hG hfr hws hHyp ⟨?_, ?_⟩
      · intro Y' hlt hHyp'
        exact ihn W iF iD G z A₀ x Y' hG hfr hws (by omega) hHyp'
      · intro S z' A' x' Y' hG' hfr' hws' hlt hHyp'
        exact ihn ↥S (Fintype.ofFinite ↥S) (Classical.decEq ↥S) (G.induce S) z' A' x' Y'
          hG' hfr' hws' (by omega) hHyp'

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Claim2Uniform
