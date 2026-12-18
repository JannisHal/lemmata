-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.StripSystems
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm82RungFamily
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StripSystemBasics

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

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.StripSystems.SPGT

/-- Two prescribed rungs on distinct edges incident with one vertex extend to one
edge-indexed symmetric family of rungs. -/
theorem TwoPrescribedSymmetricRungFamily
    {V U : Type*} [Fintype V] [Fintype U]
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V)
    (hSN : IsJStripSystem G J S N)
    (u v w : U) (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w)
    (P Q : List V) (hP : IsUVRung G J S N u v P) (hQ : IsUVRung G J S N u w Q) :
    ∃ R : U → U → List V,
      (∀ a b : U, J.Adj a b → IsUVRung G J S N a b (R a b)) ∧
      (∀ a b : U, J.Adj a b → R b a = (R a b).reverse) ∧
      R u v = P ∧ R u w = Q := by
  classical
  obtain ⟨Rs, hRs, -⟩ := Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.StripSystemBasics.exists_special_rungs hSN
  obtain ⟨f, hfinj⟩ : ∃ f : U → ℕ, Function.Injective f :=
    ⟨fun a => ((Fintype.equivFin U a : Fin (Fintype.card U)) : ℕ),
      fun a b h => (Fintype.equivFin U).injective (Fin.ext h)⟩
  refine ⟨fun a b =>
      if a = u ∧ b = v then P
      else if a = v ∧ b = u then P.reverse
      else if a = u ∧ b = w then Q
      else if a = w ∧ b = u then Q.reverse
      else if f a < f b then Rs a b else (Rs b a).reverse, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only
    split_ifs with h1 h2 h3 h4 _
    · obtain ⟨rfl, rfl⟩ := h1
      exact hP
    · obtain ⟨rfl, rfl⟩ := h2
      exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm82RungFamily.rung_reverse hSN hP
    · obtain ⟨rfl, rfl⟩ := h3
      exact hQ
    · obtain ⟨rfl, rfl⟩ := h4
      exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm82RungFamily.rung_reverse hSN hQ
    · exact hRs a b hab
    · exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.Thm82RungFamily.rung_reverse hSN (hRs b a hab.symm)
  · intro a b hab
    have hne : a ≠ b := hab.ne
    have hfab : f a ≠ f b := fun h => hne (hfinj h)
    dsimp only
    split_ifs <;> simp_all <;> omega
  · dsimp only
    rw [if_pos ⟨rfl, rfl⟩]
  · dsimp only
    simp [huv.ne, hvw.symm]

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
