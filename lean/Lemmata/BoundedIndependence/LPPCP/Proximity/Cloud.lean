module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Tests
public import Lemmata.BoundedIndependence.OAI.Computability.UniqueGames.PCP.FinalConstantsLemmas

/-! Cloud rounding controls readout drift as well as constraint violations. We
track one *distinct dart per event*, even when the addresses are repeated. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset
namespace LPPCP.Near

namespace Cloud
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : ConstraintGraph V E Lab)

abbrev copy (e : E) : Preprocessing.Vertex G := .inl (.inl e)

lemma mismatch (a : Preprocessing.Vertex G → Lab) :
    diff (fun e => a (copy G e)) (fun e => Preprocessing.roundLabels G a (G.tail e)) ≤
      (Preprocessing.graph G).rejectionCount a := by
  let P := DegreeReplacement.paddedGraph G (CloudPadding.dummy G)
  let b := fun v : Regularization.Vertex G => a (.inl v)
  have hc := CloudRounding.rounded_mismatch_expansion P (Regularization.cloudGraph G) b 2 (by
    intro v S hS; exact_mod_cast Regularization.cloud_expansion G v S hS)
  have h : 2 * diff b (fun d => CloudRounding.roundLabels P b (P.tail d)) ≤
      (CloudRounding.innerDisagreementSet P (Regularization.cloudGraph G) b).card := by
    exact_mod_cast hc
  calc
    _ ≤ diff b (fun d => CloudRounding.roundLabels P b (P.tail d)) :=
      diff_le Sum.inl Sum.inl_injective (fun _ he => he)
    _ ≤ (Regularization.graph G).rejectionCount b := by
      change _ ≤ (DegreeReplacement.replacementGraph P (Regularization.cloudGraph G)).rejectionCount b
      rw [CloudRounding.replacement_rejection_split]; omega
    _ = _ := by
      unfold Preprocessing.graph
      rw [LazyConstraint.rejectionCount_eq _ rfl]
      unfold Preprocessing.overlayGraph
      rw [Overlay.rejectionCount_eq _ _ rfl]
      exact (VertexPadding.paddedG_rejectionCount (Regularization.graph G) rfl a).symm
end Cloud

namespace Inc
variable {E X : Type} [DecidableEq X] (T : Test E X)
abbrev base := graph T (by decide)

variable [Fintype E] [Fintype X] [DecidableEq E]
abbrev P := Preprocessing.graph (base T)
abbrev V := Preprocessing.Vertex (base T)
abbrev slot (e : E) : Dart E 6 := ((e,0),true)
abbrev marker (e : E) : V T := Cloud.copy (base T) (slot e)

lemma lower : Fintype.card E ≤ Fintype.card (V T) :=
  Fintype.card_le_of_injective (marker T) (by
    intro a b h; exact congrArg (fun p : Dart E 6 => p.1.1) (Sum.inl.inj (Sum.inl.inj h)))

lemma upper [Nonempty E] : Fintype.card (V T × Preprocessing.Port) ≤
    Preprocessing.sizeFactor * (12 * Fintype.card E) := by
  have h := Preprocessing.dart_count_le (base T)
  rw [card_dart] at h; exact h

lemma complete (a : X → Bool) (ha : Good T a) : ∃ ℓ : V T → Lab,
    (∀ e, (P T).edgeSatisfied ℓ e = true) ∧ ∀ e, ℓ (marker T e) 0 = a (T.query e 0) := by
  refine ⟨Preprocessing.liftLabel (base T) (honestLabeling T a),?_,fun _ => rfl⟩
  apply ((P T).rejectionCount_eq_zero_iff _).mp
  rw [Preprocessing.lift_rejectionCount]
  exact ((base T).rejectionCount_eq_zero_iff _).mpr (perfect_completeness T _ a ha)

lemma decode (ℓ : V T → Lab) : ∃ a : X → Bool,
    2 * verifierRejectionCount T a ≤ (P T).rejectionCount ℓ ∧
    diff (fun e => ℓ (marker T e) 0) (fun e => a (T.query e 0)) ≤ (P T).rejectionCount ℓ := by
  let b := Preprocessing.roundLabels (base T) ℓ
  refine ⟨decodedAssignment (by decide) b,
    (rejection_count_bound T (by decide) b).trans (Preprocessing.soundness (base T) ℓ),?_⟩
  refine le_trans (diff_le slot (fun _ _ h => congrArg (fun d : Dart E 6 => d.1.1) h) ?_)
    (Cloud.mismatch (base T) ℓ)
  exact fun _ h he => h (congrFun he 0)
end Inc
end LPPCP.Near
