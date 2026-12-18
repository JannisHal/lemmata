-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Claim4Parity
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Claim4Bridge
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Claim4FirstMiss
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Claim4Selection
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Claim4Closing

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

/-! Assembly of the printed proof of claim (4) of 17.5. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Claim4Main

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Optimal
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Claim4Setup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {z : V} {c : Counterexample G z}

/-- PAPER: "For every subpath `P'` of `P`, if the ends of `P'` are adjacent
to `x₁`, then there are an even number of `W`-complete edges in `P'`." -/
theorem main (hG : InF7 G) (s : Setup c) (hopt : IsOptimal c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁)) :
    ∀ a d (had : a < d) (hd : d < c.core.p.length),
      G.Adj s.x₁ (c.core.p[a]'(lt_trans had hd)) →
      G.Adj s.x₁ (c.core.p[d]'hd) →
      Even (edges G (wSet s) ((c.core.p.drop a).take (d - a + 1))).ncard := by
  apply Thm175Claim4Parity.parity_of_intervals_without_internal_neighbor
    G (wSet s) c.core.p c.core.hp.1 s.x₁
  intro a d had hd hxa hxd hno
  by_contra hneven
  have ho := Nat.not_even_iff_odd.mp hneven
  obtain ⟨heven, i, hi, hai, hijd, hiW, hjW, hlocal⟩ :=
    Thm175Claim4Exceptional.two_consecutive hG s hfirst a d had hd hxa hxd hno ho
  obtain ⟨h1, hp₂W, hbound⟩ := Thm175Claim4Bridge.restricted_complete_vertices
    hG s hfirst a d had hd hxa hxd hno heven i hi hai hijd hiW hjW hlocal
  have ht0 := Thm175Claim4FirstMiss.first_miss_zero hG s hfirst
  obtain ⟨u, v, huP, hvP, hune, hvne, huv, huW, hvV⟩ :=
    Thm175Claim4Selection.adjacent_completions hG s hopt hfirst ht0 h1 hp₂W hbound
  exact Thm175Claim4Closing.adjacent_complete_contradiction hG s hfirst ht0 h1 hp₂W
    u v huP hvP hune hvne huv huW hvV

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm175Claim4Main
