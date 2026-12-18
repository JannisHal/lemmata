-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm224Claims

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S22

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm224Claims

/-- **22.4** — the paper's proof.  *"We assume for a contradiction that `y` has no neighbour in
`A_t ∪ {x_{t+1}}`.  Let `y-u₁-⋯-uₙ` be a minimal subpath of `T \ z` such that `uₙ` has a neighbour
in `A_t` …"*, then claims (1)–(7) and the final 2.10 / 17.1 paragraph.  The claims live in
`Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm224Claims`; this is the assembly. -/
theorem thm_22_4 (G : SimpleGraph V) (hG : InF8 G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ v : V, IsKite G C Y v)
    (z : V) (x : ℕ → V) (T : List V) (hT : IsTail G C Y z (x 0) (x 1) T)
    (y : V) (R : List V) (hTshape : T = z :: y :: R)
    (A₀ : Set V) (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (t : ℕ) (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y})) :
    ∃ a ∈ (wheelSystemA G z A₀ x t ∪ {x (t + 1)} : Set V), G.Adj y a := by
  -- *"We assume for a contradiction that `y` has no neighbour in `A_t ∪ {x_{t+1}}`."*
  by_contra hcon0
  push Not at hcon0
  have hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}) := hcon0
  -- *"Let `y-u₁-⋯-uₙ` be a minimal subpath of `T \ z` such that `uₙ` has a neighbour in `A_t`."*
  obtain ⟨u, hu⟩ := exists_uPath hG hopt hT hTshape hA₀ hhub hcon
  -- (2) *"… and so `n` is even."*
  have hlen : Even u.length :=
    uPath_length_even hG hopt hnokite hT hTshape hA₀ hhub hcon hu
  -- (3) *"`x_{t+1}` is adjacent to one of `u₁,…,u_{n−1}`."*
  have hadj : ∃ v ∈ u.dropLast, G.Adj (x (t + 1)) v :=
    xt1_adj_dropLast hG hopt hnokite hT hTshape hA₀ hhub hcon hu hlen
  -- (7) *"None of `u₁,…,u_{n−1}` is `X_t`-complete."*
  have hXt : ∀ v ∈ u.dropLast, ¬ VertexComplete G v (wheelSystemX x t) :=
    no_dropLast_Xt_complete hG hopt hnokite hT hTshape hA₀ hhub hcon hu hlen
  -- the final paragraph: 2.10 gives a leap or a hat; the leap contradicts 13.6 and the hat
  -- contradicts 17.1.
  exact endgame hG hopt hnokite hT hTshape hA₀ hhub hcon hu hlen hadj hXt


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S22
