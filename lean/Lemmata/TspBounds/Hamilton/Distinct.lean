module

public import Lemmata.TspBounds.Hamilton.Incidence
public import Lemmata.TspBounds.Common.Simple

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! No multiple edges and no loops. In particular a cubic degree count
on indexed edges is also a cubic degree count in the simple graph. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)

namespace Bundle
variable {C E H : Type} (s : H → Strip) (L : Road C H)

lemma mid_inj {a b : H} {x : (s a).Node} {y : (s b).Node}
    (h : mid (C := C) a x = mid b y) : a = b :=
  congrArg Sigma.fst (Sum.inr.inj h)

lemma inner_simple (C : Type) : (innerRoad s C).Simple := by
  constructor
  · rintro ⟨a,e⟩
    simpa [innerRoad,mid] using (s a).simple e
  · rintro ⟨a,e⟩ ⟨b,d⟩ h
    have hab : a = b := h.elim (fun h => mid_inj s h.1) (fun h => mid_inj s h.1)
    subst b
    have he : (s a).road.Touches e ((s a).road.src d) ((s a).road.dst d) := by
      simpa [innerRoad,Touches,mid] using h
    rw [(s a).unique _ _ he]

lemma simple {G : Road C E} (g : G.Simple) : (bundle s G L).Simple := by
  have hf : (first s L).Simple := by
    refine ⟨fun _ => Sum.inl_ne_inr,fun a b h => ?_⟩
    exact h.elim (fun h => mid_inj s h.2) (fun h => (Sum.inl_ne_inr h.1).elim)
  have he : (finalEdge s L).Simple := by
    refine ⟨fun _ => Sum.inl_ne_inr,fun a b h => ?_⟩
    exact h.elim (fun h => mid_inj s h.2) (fun h => (Sum.inl_ne_inr h.1).elim)
  have hd : ∀ a b, ¬ (first s L).Touches a ((finalEdge s L).src b) ((finalEdge s L).dst b) := by
    rintro a b (⟨_,h⟩|⟨h,_⟩)
    · have ha : a = b := mid_inj s h
      subst b
      exact (s a).ne_last (by simpa [first,finalEdge,mid] using h)
    · exact Sum.inl_ne_inr h
  refine (g.change Sum.inl_injective).join ((hf.join he hd).join (inner_simple s C) ?_) ?_
  · rintro (a|a) e <;> simp [Touches,join,first,finalEdge,innerRoad,mid]
  · rintro e ((a|a)|h) <;> simp [Touches,change,join,first,finalEdge,innerRoad,mid]

end Bundle

variable {I V : Type}

lemma rails_simple (I : Type) : (rails I).Simple := by
  have hu : ∀ a b, (start a = start b ∧ start a + 1 = start b + 1) ∨
      (start a = start b + 1 ∧ start a + 1 = start b) → a = b := by decide +kernel
  refine ⟨fun h => ?_,?_⟩
  · simp [rails]
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [rails,Touches,Prod.mk.injEq] at h
    exact Prod.ext (by tauto) (hu a b (by tauto))

namespace Network
variable (P : Network I V) (b : Cube I)

lemma wires_simple : (P.wires b).Simple := by
  refine ⟨fun e h => Bool.false_ne_true (P.contact_inj b h).2,?_⟩
  intro e a h
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · exact (P.contact_inj b h).1
  · exact (Bool.false_ne_true (P.contact_inj b h).2).elim

lemma different_back (p : Port I) : p.1 ≠ (P.next.symm p).1 := by
  simpa only [Equiv.apply_symm_apply] using P.different (P.next.symm p)

lemma frame_simple : (P.frame b).Simple := by
  apply (rails_simple I).join (P.wires_simple b)
  rintro a p (⟨ha,hb⟩|⟨ha,hb⟩)
  · exact P.different_back p ((congrArg Prod.fst ha).symm.trans (congrArg Prod.fst hb))
  · exact P.different_back p ((congrArg Prod.fst hb).symm.trans (congrArg Prod.fst ha))

lemma road_simple (σ : Equiv.Perm I) (s : Tie I → Strip) :
    (P.road b σ s).Simple := Bundle.simple _ _ (P.frame_simple b)

variable [Fintype I] [DecidableEq I]

lemma degrees (σ : Equiv.Perm I) (s : Tie I → Strip) (v : City s) :
    (P.road b σ s).deg (fun _ => 1) v ≤ 3 ∧
    ((∀ a, (s a).chords ≠ 0) → (P.road b σ s).deg (fun _ => 1) v = 3) := by
  rcases v with x|⟨a,x⟩
  · rw [road,Bundle.core_all]
    have h := P.three b σ x
    simp only [core,deg_join,Function.comp_def] at h
    exact ⟨h.le,fun _ => h⟩
  · have h := Bundle.inner_all s (P.frame b) (ties σ) a x
    change (P.road b σ s).deg _ (.inr ⟨a,x⟩) = _ at h
    rw [h]
    split <;> grind

end Network
end Hamilton
