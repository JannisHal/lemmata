-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Setup
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Claim2Gap
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Claim2Localization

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
# Claim (2) of the printed proof of 19.2

PAPER (printed p. 118):

> **(2)** *Either `x₂` is `Y₀`-complete and nonadjacent to `y`, or `z` is `Y`-complete and
> there is a path `x₀-p₁-⋯-pₙ-x₁` from `x₀` to `x₁` with interior in `A`, containing at
> least two `Y₀`-complete edges.*
>
> *For if `x₂` is `Y₀`-complete the first assertion holds, so we assume not; and in
> particular `Y₀` is nonempty.  From the minimality of `|Y|`, `z` is `Y₀`-complete and
> therefore `Y`-complete, and there is a path as in the claim.  This proves (2).*

(Here `y` is the vertex produced by claim (1) and `Y₀ = Y \ {y}`.)

The printed step applies the induction inside the graph induced on
`A ∪ {x₀,x₁,x₂,z} ∪ Y₀`, with the frame `(z,A)`: there the set called `A₁` is `A`
itself, so the wheel it returns has its rim inside `{x₀,x₁,z} ∪ A`.  That is
`Thm192Claim2Localization.inductive_wheel_with_rim_in_A`, and it is why the
induction hypothesis `ih` carries `Thm192Setup.IHInduced` alongside the usual
clause for smaller hubs in the same graph.

The wheel-to-path step and its edge count are proved separately, as
`Thm192Claim2Gap.path_in_minimal_A_of_inductive_wheel`.  That step uses the Berge
hypothesis, without which it is false, and the fact that both ends `x₀, x₁` of the path
are `Y₀`-complete.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Claim2

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Setup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Claim **(2)** of the printed proof: *"Either `x₂` is `Y₀`-complete and nonadjacent
to `y`, or `z` is `Y`-complete and there is a path `x₀-p₁-⋯-p_n-x₁` from `x₀` to `x₁`
with interior in `A`, containing at least two `Y₀`-complete edges."*

The proof uses the induction in the localized form described in the module header. -/
theorem claim2 (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : Hyp192 G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → Hyp192 G z A₀ x Y' → Concl192 G z A₀ x Y') ∧
      Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Setup.IHInduced G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : GoodA G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, GoodA G z A₀ x Y y B → A.ncard ≤ B.ncard) :
    (VertexComplete G (x 2) (Y \ {y}) ∧ ¬ G.Adj (x 2) y) ∨
    (VertexComplete G z Y ∧
      ∃ P : List V, IsPathFrom G P (x 0) (x 1) ∧
        (∀ w ∈ SPGT.interior P, w ∈ A) ∧
        2 ≤ {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧
              EdgeComplete G (Y \ {y}) u v}.ncard) := by
  classical
  by_cases hx2c : VertexComplete G (x 2) (Y \ {y})
  · left
    refine ⟨hx2c, ?_⟩
    intro hx2y
    apply hHyp.2.2.2.2.1
    intro w hwY
    by_cases hwy : w = y
    · simpa [hwy] using hx2y
    · exact hx2c w ⟨hwY, by simpa using hwy⟩
  · right
    have hY0ne : (Y \ {y}).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      apply hx2c
      rw [hne]
      intro w hw
      exact absurd hw (Set.notMem_empty w)
    have hY0anti : AnticonnectedSet G (Y \ {y}) := by
      rcases hY0 with he | ha
      · exact (Set.nonempty_iff_ne_empty.mp hY0ne he).elim
      · exact ha
    have hcard : (Y \ {y}).ncard < Y.ncard := by
      rw [Set.ncard_diff_singleton_of_mem hyY]
      have hpos : 0 < Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr ⟨y, hyY⟩
      omega
    have hHyp0 : Hyp192 G z A₀ x (Y \ {y}) := by
      refine ⟨?_, hY0anti, ?_, ?_, hx2c, ?_⟩
      · intro w hw
        exact hHyp.1 w hw.1
      · intro w hw
        exact hHyp.2.2.1 w hw.1
      · intro w hw
        exact hHyp.2.2.2.1 w hw.1
      · intro w hw hn2
        exact hHyp.2.2.2.2.2 w hw.1 hn2
    have hcon0 : Concl192 G z A₀ x (Y \ {y}) := ih.1 _ hcard hHyp0
    have hzY : VertexComplete G z Y := by
      intro w hwY
      by_cases hwy : w = y
      · simpa [hwy] using hyz.symm
      · exact hcon0.1 w ⟨hwY, by simpa using hwy⟩
    refine ⟨hzY, ?_⟩
    have hlocal := Thm192Claim2Localization.inductive_wheel_with_rim_in_A
      G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0anti A hA hAmin hx2c hcon0
    exact Thm192Claim2Gap.path_in_minimal_A_of_inductive_wheel
      G hG.1.1.1.1 z A₀ x hws Y y A hA hAmin
      (fun w hw => hHyp.2.2.1 w hw.1)
      (fun w hw => hHyp.2.2.2.1 w hw.1) ⟨hcon0.1, hlocal⟩

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Claim2
