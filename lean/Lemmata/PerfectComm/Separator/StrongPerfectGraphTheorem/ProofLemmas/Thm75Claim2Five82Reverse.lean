-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Mathlib
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Setup
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.PathBasics
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.TrackSlice
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SubdivisionCounting
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm57Claim2Structure
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Claim2Five82AppearanceData
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Claim2Five82Dominance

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
# Reversing the names of the two distinguished branch ends

PAPER (proof of 7.5, claim (2), printed p. 37): *"(This is without loss of generality, because
in this case 2, there is symmetry between `b₁ = c₁` and `b₂ = c₂`.)"*

Nothing in the statement of 7.5 distinguishes `c₁` from `c₂`: reversing the distinguished
branch and exchanging the two names gives the same appearance data.  This module records that
symmetry once, so that the case `b₁ = c₂, b₂ = c₁` of the 5.8.2 analysis can be handled by the
same lemmas as the case `b₁ = c₁, b₂ = c₂`.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Claim2Five82Reverse

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Tracks.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Setup
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Claim2Five82AppearanceData
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Claim2Five82Dominance

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}

/-- The same appearance, with its distinguished branch traversed in the other direction. -/
def BranchAppearance.rev (a : BranchAppearance G J) : BranchAppearance G J where
  m := a.m
  H := a.H
  K := a.K
  φ := a.φ
  happ := a.happ
  B := a.B.reverse
  c₁ := a.c₂
  c₂ := a.c₁
  hbranch := Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm57Claim2Structure.isBranch_reverse a.hbranch
  hfrom := Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.TrackSlice.isTrackFrom_reverse a.hfrom
  hodd := by
    have h : trackLength a.B.reverse = trackLength a.B := by simp [trackLength]
    rw [h]; exact a.hodd
  hlen := by
    have h : trackLength a.B.reverse = trackLength a.B := by simp [trackLength]
    rw [h]; exact a.hlen

@[simp] theorem rev_K (a : BranchAppearance G J) : (BranchAppearance.rev a).K = a.K := rfl

@[simp] theorem rev_leftClique (a : BranchAppearance G J) :
    (BranchAppearance.rev a).leftClique = a.rightClique := rfl

@[simp] theorem rev_rightClique (a : BranchAppearance G J) :
    (BranchAppearance.rev a).rightClique = a.leftClique := rfl

@[simp] theorem rev_rung (a : BranchAppearance G J) : (BranchAppearance.rev a).rung = a.rung := by
  show {x : V | ∃ (e : Sym2 (Fin a.m)) (he : e ∈ a.H.edgeSet),
      e ∈ trackEdges a.B.reverse ∧ x = (↑(a.φ ⟨e, he⟩) : V)} = _
  rw [Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.SubdivisionCounting.trackEdges_reverse]
  rfl

/-- `OneCliqueReplacement` is symmetric under exchanging the two distinguished ends on both
sides: its first alternative is preserved, and the two nontrivial alternatives swap. -/
theorem oneCliqueReplacement_swap {N₁ N₂ N₁' N₂' : Set V}
    (h : OneCliqueReplacement G N₁ N₂ N₁' N₂') : OneCliqueReplacement G N₂ N₁ N₂' N₁' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- The same-branch witness for the reversed names. -/
def sameBranchReplacementDataRev {N₁ N₂ K Rset T F : Set V} {a : BranchAppearance G J}
    (d : SameBranchReplacementData G N₁ N₂ K Rset T F a) :
    SameBranchReplacementData G N₂ N₁ K Rset T F (BranchAppearance.rev a) where
  r₁ := d.r₂
  r₂ := d.r₁
  p₁ := d.p₂
  p₂ := d.p₁
  P := d.P.reverse
  hP := Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.PathBasics.isPathFrom_reverse d.hP
  hPF := fun x hx => d.hPF x (List.mem_reverse.mp hx)
  hr₁ := d.hr₂
  hr₂ := d.hr₁
  h₁ := d.h₂
  h₂ := d.h₁
  hno := by
    intro x hx y hy hadj
    rcases d.hno x (List.mem_reverse.mp hx) y hy hadj with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  hno_T := d.hno_T.symm
  hleft := d.hright
  hright := d.hleft
  hrung := by
    rw [rev_rung, d.hrung]
    ext x
    simp

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm75Claim2Five82Reverse
