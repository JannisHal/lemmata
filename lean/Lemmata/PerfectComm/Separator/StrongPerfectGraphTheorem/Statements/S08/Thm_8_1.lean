-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.StripSystems
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StripSystemBasics
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm81Cycle
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm81CycleEven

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S08

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.StripSystems Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.StripSystems.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Overshadowed.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **8.1** (printed p. 40)

PAPER: *"Let `(S,N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected.
Then for every `uv ∈ E(J)`, all `uv`-rungs have lengths of the same parity."*

Notes on the transcription.

* A `uv`-rung is `StripSystems.IsUVRung G J S N u v R`, a path of `G` given by the list `R`
  of its vertices in order, and its length is `Core.pathLength R`.
* *"All `uv`-rungs have lengths of the same parity"* is: any two `uv`-rungs have lengths of
  the same parity.  (The `IsUVRung` predicate already carries `J.Adj u v`, so the hypothesis
  `huv` merely records the paper's `uv ∈ E(J)`.) -/
theorem thm_8_1 {U : Type*} [Fintype U] (G : SimpleGraph V) (hG : Berge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (u v : U) (huv : J.Adj u v) (R R' : List V)
    (hR : IsUVRung G J S N u v R) (hR' : IsUVRung G J S N u v R') :
    (Even (pathLength R) ↔ Even (pathLength R')) := by
  classical
  -- "Since `J` is 3-connected, there is a cycle `C` of `J` with `|V(C)| ≥ 4` and `uv ∈ E(C)`."
  obtain ⟨w, hw2, hnd, hadj⟩ :=
    Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm81Cycle.exists_cycle_through_edge J hJ huv
  -- "For each `xy ∈ E(C)` different from `uv`, choose an `xy`-rung `R_xy`."
  obtain ⟨Rs, hRs, -⟩ := Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StripSystemBasics.exists_special_rungs hSN
  have hlen : 4 ≤ (u :: v :: w).length := by
    simp only [List.length_cons]
    omega
  have hrot : (u :: v :: w).rotate 1 = v :: (w ++ [u]) := by
    simp [List.rotate_cons_succ]
  have hzip : (u :: v :: w).zip ((u :: v :: w).rotate 1)
      = (u, v) :: ((v :: w).zip (w ++ [u])) := by
    rw [hrot]
    rfl
  have hune : u ∉ (v :: w) := (List.nodup_cons.mp hnd).1
  have hfst : ∀ p ∈ (v :: w).zip (w ++ [u]), p.1 ≠ u := by
    rintro ⟨a, b⟩ hp
    have := (List.of_mem_zip hp).1
    intro hau
    exact hune (hau ▸ this)
  -- The key computation: for any `uv`-rung `Q`, the hole through `Q` and the `R_xy` is even.
  have key : ∀ Q : List V, IsUVRung G J S N u v Q →
      Even (pathLength Q +
        ((((v :: w).zip (w ++ [u])).map (fun p => pathLength (Rs p.1 p.2))).sum
          + (u :: v :: w).length)) := by
    intro Q hQ
    set F : U → U → List V := fun x y => if x = u ∧ y = v then Q else Rs x y with hF
    have hFuv : F u v = Q := by simp [hF]
    have hFother : ∀ p ∈ (v :: w).zip (w ++ [u]), F p.1 p.2 = Rs p.1 p.2 := by
      intro p hp
      have := hfst p hp
      simp [hF, this]
    have hFother' : ∀ p ∈ (v :: w).zip (w ++ [u]),
        pathLength (F p.1 p.2) = pathLength (Rs p.1 p.2) := by
      intro p hp
      rw [hFother p hp]
    have hmain := Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm81CycleEven.even_cycle_sum G hG J S N hSN
      (u :: v :: w) hlen hnd hadj F ?_
    · rw [hzip] at hmain
      simp only [List.map_cons, List.sum_cons] at hmain
      rw [hFuv] at hmain
      rw [List.map_congr_left hFother'] at hmain
      · rw [← add_assoc]
        exact hmain
    · intro p hp
      rw [hzip] at hp
      rcases List.mem_cons.mp hp with h | h
      · subst h
        simpa [hFuv] using hQ
      · rw [hFother p h]
        exact hRs p.1 p.2 (hadj p (by rw [hzip]; exact List.mem_cons_of_mem _ h))
  have h1 := key R hR
  have h2 := key R' hR'
  rw [Nat.even_add] at h1 h2
  exact h1.trans h2.symm


end SPGT

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S08
