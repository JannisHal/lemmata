module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Switch

/-! Read the pentagons and private wires in a retained tour. The proof uses
only ordinary degree equations and the two-end inequality on every guard. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic.Network
open Core
variable {A R : Type} [Fintype A] [Fintype R] {P : Network A R} {s : A → Bool}

def odd (P : Network A R) (s w : A → Bool) (j : R) :=
  ((P.report s w j none ^^ P.report s w j (some false)) ^^ P.report s w j (some true)).toNat

namespace Retained
variable (C : P.Retained s)

def missing (j : R) (b : Bool) := if b then 1-C.endBit (.inr j) false else 1-C.endBit (.inr (P.next.symm j)) true

def rowFee (j : R) := (∑ c, C.fee (tap j c)) + (∑ b, C.fee (gate j b)) + ∑ b, C.missing j b

def request (a : A) := C.dissent a (!(s a)) (C.read a)
def privateFee (a : A) := C.dissent a (s a) (C.read a)

def front (j : R) (c : Color) := C.edge (tap j c) (P.back s j c)

def short (j : R) (b : Bool) := C.edge (tap j (some b)) (tap j none)
def endArc (j : R) (b : Bool) := C.edge (tap j (some b)) (gate j b)
def middle (j : R) := C.edge (gate j false) (gate j true)

lemma actual (j : R) (c : Color) : C.ext (P.side j c) (!(s (P.side j c))) = C.front j c := by
  simp [ext,Frame.outlet,front,edge]; exact C.symm ..

lemma report_ok (j : R) (c : Color) (he : C.request (P.side j c) = 0) :
    C.front j c = (P.report s C.read j c).toNat := by
  have hb := C.ext_le (P.side j c) (!(s (P.side j c)))
  rw [request,dissent,C.actual] at he; rw [C.actual] at hb
  unfold Frame.report
  cases h₁ : s (P.side j c) <;> cases h₂ : C.read (P.side j c) <;> simp [h₁,h₂] at he ⊢ <;> omega

lemma middle_tap (j : R) : C.fee (tap j none) + (C.short j false + (C.short j true + C.front j none)) = 2 := by
  have h := C.balance (tap j none)
  simp [Frame.base,Frame.back,Frame.exit] at h
  have he (b) : C.short j b = C.edge (tap j none) (tap j (some b)) := C.symm ..
  rw [he,he]; exact h

lemma side_tap (j : R) (b : Bool) : C.fee (tap j (some b)) + (C.short j b +
    (C.endArc j b + C.front j (some b))) = 2 := by
  have h := C.balance (tap j (some b))
  simp [Frame.base,Frame.back,Frame.exit] at h; exact h

lemma gate_eq (j : R) (b : Bool) : C.fee (gate j b) + C.middle j + C.endArc j b = 1 + C.missing j b := by
  have h := C.balance (gate j b)
  have he : C.endArc j b = C.edge (gate j b) (tap j (some b)) := C.symm ..
  rw [he]
  cases b
  · have := C.bit (.inr (P.next.symm j)) true
    simp [Frame.base,Frame.exit] at h; simp only [missing,middle,Bool.false_eq_true,↓reduceIte]; omega
  · have := C.bit (.inr j) false
    have he' : C.middle j = C.edge (gate j true) (gate j false) := C.symm ..
    rw [he']; simp [Frame.base,Frame.exit] at h; simp only [missing,↓reduceIte]; omega

lemma odd_le (j : R) : P.odd s C.read j ≤ C.rowFee j + ∑ c, C.request (P.side j c) := by
  have h1 : P.odd s C.read j ≤ 1 := by unfold odd; cases (_ ^^ _) <;> decide
  by_cases h : C.rowFee j + ∑ c, C.request (P.side j c) = 0
  · have hr (c) := C.report_ok j c (by
      have := single_le_sum (s := univ) (f := fun d => C.request (P.side j d)) (fun _ _ => Nat.zero_le _) (mem_univ c)
      omega)
    have he := C.middle_tap j; have hl := C.side_tap j false; have hu := C.side_tap j true
    have ha := C.gate_eq j false; have hb := C.gate_eq j true
    simp only [hr] at he hl hu
    rw [h]; simp only [rowFee,Fintype.sum_option,Fintype.sum_bool] at h
    unfold odd
    cases h₀ : P.report s C.read j none <;> cases h₁ : P.report s C.read j (some false) <;>
      cases h₂ : P.report s C.read j (some true) <;> simp [h₀,h₁,h₂] at he hl hu ⊢ <;> omega
  · omega

lemma peer_bit (a : A) : C.ext (P.peer a) (s (P.peer a)) = C.ext a (s a) := by
  simp [ext,Frame.dest,edge]; exact C.symm ..

lemma private_ok (a : A) (he : C.privateFee a = 0) :
    C.ext a (s a) = if s a = C.read a then 1 else 0 := by
  unfold privateFee dissent at he; have := C.ext_le a (s a); split_ifs at he ⊢ <;> omega

lemma wire_le (hs : ∀ a, s (P.peer a) = s a) (a : A) :
    (C.read a ^^ C.read (P.peer a)).toNat ≤ C.privateFee a + C.privateFee (P.peer a) := by
  by_cases he : C.privateFee a + C.privateFee (P.peer a) = 0
  · have h := C.peer_bit a
    rw [C.private_ok _ (by omega),C.private_ok _ (by omega),hs] at h
    cases ha : C.read a <;> cases hb : C.read (P.peer a) <;> cases hc : s a <;> simp [ha,hb,hc] at h ⊢
  · cases (_ ^^ _) <;> simp; omega

lemma split_error (a : A) : C.request a + C.privateFee a = C.errors a (C.read a) := by
  unfold request privateFee errors; cases s a <;> simp [add_comm]
end Retained
end LPPCP.Graphic.Network
