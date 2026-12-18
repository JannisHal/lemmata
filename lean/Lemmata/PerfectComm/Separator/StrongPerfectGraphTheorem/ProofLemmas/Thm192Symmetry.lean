-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes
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
# The `x₀ ↔ x₁` symmetry of a wheel system, for §19.2

PAPER (printed p. 116): *"Note that this definition is symmetric between `x₀, x₁`, so
`x₁, x₀, x₂,…,x_t` is another wheel system."*

That remark is what licenses the printed *"say"* / *"from the symmetry we may assume"* in
claims (7) (twice), (8), (10) and in the interlude before (11) of the proof of 19.2.  The
transport is stated here, as a public lemma, so that the separate lemmas for the claims of 19.2
can use it.

`sw x` is the sequence `x₁, x₀, x₂, x₃, …`.  Everything §19.2 predicates of a wheel system —
`IsWheelSystem`, `Hyp192`, `Concl192`, `GoodA`, and `A₁` itself — is invariant under it, and
`sw` is an involution (`sw_sw`), so the transport runs in both directions.

`isWheel_congr` is the companion fact needed whenever the symmetry is applied to a rim: the
hole `z-x₀-P-x₁-z` read backwards is `z-x₁-P̄-x₀-z`, a *different list* with the same vertices
and the same length, and `IsWheel` transports along any such re-listing.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Symmetry

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Wheels.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.WheelSystems.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Classes.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Setup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Transport of `IsWheel` along a re-listing of the rim with the same vertices and the
same length (used for the `x₀ ↔ x₁` symmetry, where the rim `z-x₀-P-x₁-z` is read backwards
as `z-x₁-P̄-x₀-z`). -/
theorem isWheel_congr {G : SimpleGraph V} {W : Set V} {C D : List V}
    (hD : IsHoleList G D) (hlen : C.length = D.length) (hmem : ∀ v : V, v ∈ D ↔ v ∈ C)
    (h : IsWheel G C W) : IsWheel G D W := by
  obtain ⟨⟨-, hC6⟩, ⟨hWne, hWanti, hWdisj⟩, a, b, c, d, ha, hb, hc, hd, hab, hcd,
    hac, had, hbc, hbd⟩ := h
  refine ⟨⟨hD, ?_⟩, ⟨hWne, hWanti, ?_⟩, a, b, c, d, (hmem a).mpr ha, (hmem b).mpr hb,
    (hmem c).mpr hc, (hmem d).mpr hd, hab, hcd, hac, had, hbc, hbd⟩
  · simpa [holeLength, ← hlen] using hC6
  · intro v hv
    exact hWdisj v ((hmem v).mp hv)

/-- The sequence `x₁, x₀, x₂, x₃, …`. -/
def sw (x : ℕ → V) : ℕ → V :=
  fun n => if n = 0 then x 1 else if n = 1 then x 0 else x n

theorem sw_zero (x : ℕ → V) : sw x 0 = x 1 := by simp [sw]

theorem sw_one (x : ℕ → V) : sw x 1 = x 0 := by simp [sw]

theorem sw_two (x : ℕ → V) : sw x 2 = x 2 := by simp [sw]

theorem sw_apply (x : ℕ → V) (n : ℕ) :
    sw x n = x (if n = 0 then 1 else if n = 1 then 0 else n) := by
  simp only [sw]; split_ifs <;> rfl

theorem sw_sw (x : ℕ → V) : sw (sw x) = x := by
  funext n
  by_cases h0 : n = 0
  · subst h0; rw [sw_zero, sw_one]
  by_cases h1 : n = 1
  · subst h1; rw [sw_one, sw_zero]
  · rw [sw_apply, sw_apply]
    simp [h0, h1]

theorem sw_X1 (x : ℕ → V) : wheelSystemX (sw x) 1 = wheelSystemX x 1 := by
  rw [Thm192Setup.wheelSystemX_one, Thm192Setup.wheelSystemX_one, sw_zero, sw_one]
  exact Set.pair_comm _ _

theorem sw_A1 (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) :
    wheelSystemA G z A₀ (sw x) 1 = wheelSystemA G z A₀ x 1 := by
  simp only [wheelSystemA, sw_X1]

/-- *"`x₁, x₀, x₂,…,x_t` is another wheel system"*. -/
theorem sw_ws {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) : IsWheelSystem G z A₀ (sw x) 2 := by
  obtain ⟨h1, hinj, hout, ⟨he0, he1, hnc⟩, hcond2, hcond3, hz⟩ := hws
  refine ⟨h1, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j hj k hk hjk
    rw [sw_apply, sw_apply] at hjk
    have := hinj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) hjk
    split_ifs at this <;> omega
  · intro j hj
    rw [sw_apply]
    exact hout _ (by split_ifs <;> omega)
  · rw [sw_zero]; exact he1
  · rw [sw_one]; exact he0
  · intro a ha hcon
    refine hnc a ha ?_
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    refine hcon v ?_
    simp only [sw_zero, sw_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · intro i hi2 hi2'
    have hi : i = 2 := by omega
    subst hi
    obtain ⟨B, hB0, hBc, ⟨b, hbB, hadj⟩, hBz, hBX⟩ := hcond2 2 (by omega) (by omega)
    exact ⟨B, hB0, hBc, ⟨b, hbB, by rw [sw_two]; exact hadj⟩, hBz,
      by simp only [show (2 : ℕ) - 1 = 1 from rfl, sw_X1]; exact hBX⟩
  · intro i hi1 hi2
    interval_cases i
    · intro hcon
      refine hcond3 1 (by omega) (by omega) ?_
      intro v hv
      obtain ⟨j, hj, rfl⟩ := hv
      have hj0 : j = 0 := by omega
      subst hj0
      have h := hcon (sw x 0) ⟨0, le_rfl, rfl⟩
      rw [sw_zero, sw_one] at h
      exact h.symm
    · simp only [sw_two, show (2 : ℕ) - 1 = 1 from rfl, sw_X1]
      exact hcond3 2 (by omega) (by omega)
  · intro j hj
    rw [sw_apply]
    exact hz _ (by split_ifs <;> omega)

theorem sw_hyp {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    (h : Hyp192 G z A₀ x Y) : Hyp192 G z A₀ (sw x) Y := by
  obtain ⟨hsub, hanti, h0, h1, h2, hnb⟩ := h
  refine ⟨?_, hanti, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨ha, hb, hc, hd⟩ := hsub w hw
    exact ⟨ha, by rw [sw_zero]; exact hc, by rw [sw_one]; exact hb, by rw [sw_two]; exact hd⟩
  · rw [sw_zero]; exact h1
  · rw [sw_one]; exact h0
  · rw [sw_two]; exact h2
  · intro w hw hnadj
    rw [sw_two] at hnadj
    rw [sw_A1]
    exact hnb w hw hnadj

theorem sw_concl {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    (h : Concl192 G z A₀ x Y) : Concl192 G z A₀ (sw x) Y := by
  obtain ⟨hz, C, hW, h0, h1, hzC, hCsub⟩ := h
  refine ⟨hz, C, hW, by rw [sw_zero]; exact h1, by rw [sw_one]; exact h0, hzC, ?_⟩
  rw [sw_zero, sw_one, sw_A1]
  intro v hv
  rcases hCsub hv with hh | hh
  · refine Or.inl ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh ⊢
    tauto
  · exact Or.inr hh

theorem sw_goodA {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    {y : V} {A : Set V} (h : GoodA G z A₀ x Y y A) : GoodA G z A₀ (sw x) Y y A := by
  obtain ⟨hsub, hconn, h0, h1, h2, hY, hy⟩ := h
  exact ⟨by rw [sw_A1]; exact hsub, hconn, by rw [sw_zero]; exact h1,
    by rw [sw_one]; exact h0, by rw [sw_two]; exact h2,
    by simpa only [sw_two] using hY, hy⟩

/-- The induction hypothesis of 19.2 transports too: every lemma for a claim of 19.2 needs this
form, since `ih` is one of its hypotheses. -/
theorem sw_ih {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → Hyp192 G z A₀ x Y' → Concl192 G z A₀ x Y') ∧
      Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Setup.IHInduced G Y.ncard) :
    (∀ Y' : Set V, Y'.ncard < Y.ncard →
      Hyp192 G z A₀ (sw x) Y' → Concl192 G z A₀ (sw x) Y') ∧
      Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Setup.IHInduced G Y.ncard := by
  refine ⟨?_, ih.2⟩
  intro Y' hlt hH
  have hH' : Hyp192 G z A₀ x Y' := by
    have hh := sw_hyp hH
    rwa [sw_sw] at hh
  exact sw_concl (ih.1 Y' hlt hH')

/-- Minimality of `A` transports as well. -/
theorem sw_goodA_min {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    {y : V} {A : Set V}
    (hAmin : ∀ B : Set V, GoodA G z A₀ x Y y B → A.ncard ≤ B.ncard) :
    ∀ B : Set V, GoodA G z A₀ (sw x) Y y B → A.ncard ≤ B.ncard := by
  intro B hB
  refine hAmin B ?_
  have hh := sw_goodA hB
  rwa [sw_sw] at hh

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm192Symmetry
