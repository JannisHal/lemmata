-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismClaim2Setup
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismBasics
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismLocalEnlargementEven
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismLocalEnlargementInterior
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismLocalEnlargementOdd
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismLocalEnlargementGaps

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Appearances.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Prisms.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Decompositions.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismBasics
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismClaim2Setup
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm106Assembly

/-- PAPER (10.6, claim (2), printed pp. 60–61):
*"But then we can add `f₁` to `A₁` and `{f₂,…,fₙ}` to `C₁`, contradicting the
maximality of the hyperprism."*

This is the first enlargement block, under the hypotheses obtained when an attachment lies in
the interior of a strip. -/
theorem interiorAttachmentYieldsBigger
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : Berge G) (hK4 : NoK4 G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalBad G A B C F)
    (hInterior : ∃ (i : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) ∧ x ∈ C i) :
    BiggerHyperprism G A B C := by
  exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismLocalEnlargementInterior.interiorAttachment
    G A B C F hG hK4 hNoBalanced hH hF hInterior

/-- PAPER (10.6, claim (2), printed pp. 61–62):
*"But then the nine sets [displayed in the paper] form a hyperprism, contrary to the
maximality of `V(H)`. This completes the argument when `n` is even."*

The displayed construction is packaged as a strictly larger hyperprism. -/
theorem evenAttachmentPathYieldsBigger
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : Berge G) (hH : IsHyperprism G A B C) (hF : MinimalBad G A B C F)
    (hNoC : ∀ x ∈ attachments G F (hyperVerts A B C), ∀ k : Fin 3, x ∉ C k)
    (i j : Fin 3) (hij : i ≠ j) (xA xB : V)
    (hxAatt : xA ∈ attachments G F (hyperVerts A B C)) (hxAA : xA ∈ A i)
    (hxBatt : xB ∈ attachments G F (hyperVerts A B C)) (hxBB : xB ∈ B j)
    (hPath : ∃ f : List V,
      f ≠ [] ∧ (∀ v ∈ f, v ∈ F) ∧
      IsPathFrom G (xA :: (f ++ [xB])) xA xB ∧
      (∀ v ∈ f, G.Adj xA v ↔ f.head? = some v) ∧
      (∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v) ∧
      F = {v : V | v ∈ f} ∧ Even f.length) :
    BiggerHyperprism G A B C := by
  exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismLocalEnlargementEven.evenAttachmentPath
    G A B C F hG hH hF hNoC i j hij xA xB hxAatt hxAA hxBatt hxBB hPath

/-- PAPER (10.6, claim (2), printed p. 62):
*"But then [the displayed nine sets] is a hyperprism, contrary to the maximality of
`V(H)`. This proves (2)."*

The displayed construction in the odd path case is packaged as a strictly larger
hyperprism. -/
theorem oddAttachmentPathYieldsBigger
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : Berge G) (hK4 : NoK4 G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalBad G A B C F)
    (hNoC : ∀ (k : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) → x ∉ C k)
    {i j : Fin 3} (hij : i ≠ j) {xA xB : V}
    (hxAatt : xA ∈ attachments G F (hyperVerts A B C)) (hxAA : xA ∈ A i)
    (hxBatt : xB ∈ attachments G F (hyperVerts A B C)) (hxBB : xB ∈ B j)
    (hPath : ∃ f : List V,
      f ≠ [] ∧ (∀ v ∈ f, v ∈ F) ∧
      IsPathFrom G (xA :: (f ++ [xB])) xA xB ∧
      (∀ v ∈ f, G.Adj xA v ↔ f.head? = some v) ∧
      (∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v) ∧
      F = {v : V | v ∈ f} ∧ Odd f.length) :
    BiggerHyperprism G A B C := by
  exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismLocalEnlargementOdd.oddAttachmentPath
    G A B C F hG hK4 hNoBalanced hH hF hNoC hij hxAatt hxAA hxBatt hxBB hPath

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HyperprismLocalEnlargementGaps
