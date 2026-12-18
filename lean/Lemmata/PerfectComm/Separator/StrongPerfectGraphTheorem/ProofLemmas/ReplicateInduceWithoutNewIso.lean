-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Replication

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

open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Replication.SPGT

theorem ReplicateInduceWithoutNewIso
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (X : Set (V ⊕ Unit))
    (hw : Sum.inr () ∉ X) :
    ∃ e : (replicateVertex G v).induce X ≃g G.induce {a : V | Sum.inl a ∈ X},
      ∀ (a : V) (ha : Sum.inl a ∈ X),
        e ⟨Sum.inl a, ha⟩ = ⟨a, ha⟩ := by
  classical
  let e : (replicateVertex G v).induce X ≃g G.induce {a : V | Sum.inl a ∈ X} :=
    { toFun := fun x =>
        match x with
        | ⟨Sum.inl a, ha⟩ => ⟨a, ha⟩
        | ⟨Sum.inr u, hu⟩ => (hw hu).elim
      invFun := fun y => ⟨Sum.inl y.1, y.2⟩
      left_inv := by
        rintro ⟨(a | u), ha⟩
        · rfl
        · exact (hw ha).elim
      right_inv := by
        rintro ⟨a, ha⟩
        rfl
      map_rel_iff' := by
        rintro ⟨(a | u), ha⟩ ⟨(b | w), hb⟩
        · rfl
        · exact (hw hb).elim
        · exact (hw ha).elim
        · exact (hw ha).elim }
  refine ⟨e, ?_⟩
  intro a ha
  rfl

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
