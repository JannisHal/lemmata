module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Factor

/-! Project a union of factor cycles to the rows. A visited switch contributes
both of its sides, and a visited guard contributes both endpoints. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic
open Core
variable {A R : Type} {P : Network A R} {s w : A → Bool} {S : Finset P.V}

def Factor.Closed {V : Type} {G : SimpleGraph V} (F : Factor G) (T : Finset V) :=
  ∀ x ∈ T, ∀ y ∈ F.nb x, y ∈ T

namespace Network

def Hit (P : Network A R) (S : Finset P.V) (x : Core A R) := P.atCore x ∈ S

def Present (P : Network A R) (S : Finset P.V) (a : A) := P.Hit S (pin a false)

def Active (P : Network A R) (S : Finset P.V) (j : R) :=
  (∃ c, P.Present S (P.side j c)) ∨ ∃ b, P.Hit S (gate j b)

structure Trace (P : Network A R) (s w : A → Bool) (S : Finset P.V) : Prop where
  ok : P.Legal s w
  closed : (P.factor s w ok).Closed S

namespace Trace
variable (h : P.Trace s w S)
include h

lemma step {x y : P.V} (hx : x ∈ S) (he : y ∈ P.chosen s w x) : y ∈ S := h.closed x hx y he

lemma same {x y : P.V} (he : y ∈ P.chosen s w x) : x ∈ S ↔ y ∈ S :=
  ⟨fun hx => h.step hx he,fun hy => h.step hy ((P.factor s w h.ok).symm he)⟩

lemma core {x y : Core A R} (ha : y ∈ P.base s x) (hb : y ≠ P.drop s w x) : P.Hit S x ↔ P.Hit S y :=
  h.same ((P.chosen_core ..).mpr ⟨hb,ha⟩)

lemma port (l : Link A R) (b : Bool) : P.Hit S (P.port l b) ↔ P.mid l (P.stop l b) ∈ S := by
  apply h.same
  exact mem_erase.mpr ⟨by simp [mid,atCore],P.port_edge s l b⟩

lemma segment (l : Link A R) (i : P.Ix l) : P.Hit S (P.port l false) ↔ P.mid l i ∈ S := by
  induction i using Fin.induction with
  | zero => exact h.port l false
  | succ i ih =>
    apply ih.trans; apply h.same
    exact mem_insert.mpr (.inr (mem_singleton.mpr (P.consecutive (i := i.castSucc) (j := i.succ) rfl).1.symm))

lemma through (l : Link A R) : P.Hit S (P.port l false) ↔ P.Hit S (P.port l true) :=
  (h.segment l _).trans (h.port l true).symm

lemma pin_eq (a : A) (b : Bool) : P.Hit S (pin a b) ↔ P.Present S a := by
  cases b
  · rfl
  · exact (h.through (.inl a)).symm

lemma guard (j : R) : P.Hit S (gate j true) ↔ P.Hit S (gate (P.next j) false) :=
  h.through (.inr j)

lemma spokes (a : A) : P.Present S a ↔ P.Hit S (hub (P.center a (!(w a)))) := by
  apply (h.pin_eq a (!(w a))).symm.trans
  apply h.core (by simp [Frame.base]); simp only [Frame.drop,Frame.external]
  split_ifs <;> simp [Frame.dest,Frame.outlet]; grind

lemma axle (a : A) : P.Hit S (hub a) ↔ P.Hit S (hub (P.pair a)) := by
  apply h.core (by simp [Frame.base]); rw [Frame.drop]; split <;> simp

lemma occupied (a : A) : P.Present S a ↔ P.Hit S (hub a) := by
  apply (h.spokes a).trans
  cases w a
  · exact Iff.rfl
  · exact (h.axle a).symm

lemma switch (a : A) : P.Present S a ↔ P.Present S (P.pair a) :=
  (h.occupied a).trans ((h.axle a).trans (h.occupied _).symm)

lemma wire {a : A} (ha : w a = s a) : P.Present S a ↔ P.Present S (P.peer a) := by
  apply (h.pin_eq a (s a)).symm.trans
  apply Iff.trans _ (h.pin_eq _ (s (P.peer a)))
  exact h.core (P.private_mem s a) (by simp [Frame.drop,ha])

lemma reported {j : R} {c : Color} (hr : P.report s w j c = true) :
    P.Present S (P.side j c) ↔ P.Hit S (tap j c) := by
  apply Iff.trans _ (h.core (P.back_mem s j c) ?_).symm
  · exact (h.pin_eq _ _).symm
  · rw [Frame.drop,Frame.omitTap.eq_def,hr]; cases c with
    | none => simp [Frame.back]
    | some b => cases P.both s w j <;> simp [Frame.back]

lemma to_gate {j : R} (b : Bool) (hb : P.both s w j = false) :
    P.Hit S (gate j b) ↔ P.Hit S (tap j (some b)) :=
  h.core (by simp [Frame.base]) (by simp [Frame.drop,Frame.omitGate,hb])

lemma paired_gate {j : R} (b : Bool) (hb : P.both s w j = true) :
    P.Hit S (gate j b) ↔ P.Hit S (gate j (!b)) :=
  h.core (by simp [Frame.base]) (by simp [Frame.drop,Frame.omitGate,hb])

lemma through_center {j : R} (b : Bool)
    (hr : P.report s w j (some b) = false ∨ P.both s w j = true) :
    P.Hit S (tap j (some b)) ↔ P.Hit S (tap j none) := by
  apply h.core (by simp [Frame.base])
  rcases hr with he|he
  · simp [Frame.drop,Frame.omitTap,he,Frame.back]
  · cases h' : P.report s w j (some b) <;> simp [Frame.drop,Frame.omitTap,he,h',Frame.back]

lemma tap_active {j : R} {c : Color} (ht : P.Hit S (tap j c)) : P.Active S j := by
  by_cases hr : P.report s w j c = true
  · exact .inl ⟨c,(h.reported hr).mpr ht⟩
  cases c with
  | some b =>
    have hb : P.both s w j = false := by cases b <;> simp [Frame.both,hr] at *
    exact .inr ⟨b,(h.to_gate b hb).mpr ht⟩
  | none =>
    have he := h.ok.even j
    by_cases h₀ : P.report s w j (some false) = true
    · have h₁ : P.both s w j = true := by simp [Frame.both,h₀]; simp [he,h₀] at hr; exact hr
      exact .inl ⟨_,(h.reported h₀).mpr ((h.through_center false (.inr h₁)).mpr ht)⟩
    · have hh : P.report s w j (some false) = false := by simpa using h₀
      exact .inr ⟨false,(h.to_gate false (by simp [Frame.both,hh])).mpr
        ((h.through_center false (.inl hh)).mpr ht)⟩

lemma hit_active {x : Core A R} (hx : P.Hit S x) : ∃ j, P.Active S j := by
  have atSide (a : A) (ha : P.Present S a) : ∃ j, P.Active S j :=
    ⟨(P.face a).1,.inl ⟨(P.face a).2,by simpa using ha⟩⟩
  cases x with
  | pin a b => exact atSide a ((h.pin_eq a b).mp hx)
  | hub a => exact atSide a ((h.occupied a).mpr hx)
  | tap j c => exact ⟨j,h.tap_active hx⟩
  | gate j b => exact ⟨j,.inr ⟨b,hx⟩⟩

lemma nonempty (hs : S.Nonempty) : ∃ j, P.Active S j := by
  obtain ⟨x,hx⟩ := hs; rcases x with x|⟨l,i⟩
  · exact h.hit_active (x := x) hx
  · exact h.hit_active ((h.segment l i).mpr hx)

end Trace
end Network
end LPPCP.Graphic
