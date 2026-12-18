module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Rows

/-! Accounting across rows, switches, and copies. `Far` uses fractional-free
endpoint bills: every actual wire change has to be paid by one of its two
ends. No bill is imposed for an unwired end. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic
open Core
namespace Network.Retained
variable {A R : Type} [Fintype A] [Fintype R] {P : Network A R} {s : A → Bool} (C : P.Retained s)

lemma guard_sum : (∑ j, ∑ b, C.missing j b) ≤ ∑ j : R, C.amount (.inr j) := by
  have h (j : R) : 1-C.endBit (.inr j) false + (1-C.endBit (.inr j) true) ≤ C.amount (.inr j) := by
    have := C.end_payment (.inr j); have := C.bit (.inr j) true; have := C.bit (.inr j) false; omega
  simp only [Fintype.sum_bool,missing,Bool.false_eq_true,↓reduceIte,sum_add_distrib]
  rw [P.next.symm.sum_comp (fun j => 1-C.endBit (.inr j) true),← sum_add_distrib]
  exact sum_le_sum (fun j _ => h j)

lemma core_sum : (∑ x : Core A R, C.fee x) =
    (∑ a, (C.fee (pin a true) + C.fee (pin a false))) + ((∑ a, C.fee (hub a)) +
      ((∑ j, ∑ c, C.fee (tap j c)) + ∑ j, ∑ b, C.fee (gate j b))) := by
  rw [← (Core.proxyTypeEquiv A R).sum_comp C.fee]
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_bool,Core.proxyTypeEquiv,Equiv.coe_fn_mk]

lemma sum_fee : (∑ a, C.feeSide a) + (∑ j, C.rowFee j) ≤ ∑ x, C.loss x := by
  have he : (∑ x, C.loss x) = (∑ x : Core A R, C.fee x) +
      ((∑ a, C.amount (.inl a)) + ∑ j, C.amount (.inr j)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]; rfl
  rw [he,C.core_sum]
  simp only [feeSide,rowFee,sum_add_distrib]
  have := C.guard_sum; omega

lemma sum_votes : (∑ a, C.request a) + (∑ a, C.privateFee a) ≤ ∑ a, C.feeSide a := by
  let e := P.swap.toPerm P.pair
  let f (a : A) := C.errors a (C.read a)
  have hw (a : A) : f a + f (e a) ≤ C.feeSide a + C.feeSide (e a) := by
    change f a + f (P.pair a) ≤ _; unfold f; rw [C.read_pair]; exact C.majority a
  have h := sum_le_sum (s := univ) (fun a _ => hw a)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp e f,Equiv.sum_comp e C.feeSide] at h
  rw [← sum_add_distrib]; simp only [C.split_error]
  change (∑ a, f a) ≤ _; omega

/-- Odd rows and potential wire-change bills together are paid by the
retained-graph deficit, with no factor for expanding paths or for padding. -/
theorem decode : (∑ j, P.odd s C.read j) + (∑ a, C.privateFee a) ≤ ∑ x, C.loss x := by
  have he := sum_le_sum (s := univ) (fun j _ => C.odd_le j)
  have hx : (∑ j, ∑ c, C.request (P.side j c)) = ∑ a, C.request a := by
    rw [← P.face.symm.sum_comp C.request,Fintype.sum_prod_type]
  rw [sum_add_distrib,hx] at he
  have := C.sum_votes; have := C.sum_fee; omega
end Network.Retained

namespace Board
variable {J E : Type} [Fintype J] [Fintype E] (D : Board J E)

def parity (s : Side E → Bool) (w : E → Bool) (j : J) :=
  let f := fun c => let a := D.face.symm (j,c); w a.1 ^^ s a
  (f none ^^ f (some false)) ^^ f (some true)

def Far (s : Side E → Bool) := ∀ (w : E → Bool) (p : Side E → ℕ),
  (∀ a, w a.1 ≠ w (D.wire a).1 → 1 ≤ p a + p (D.wire a)) →
  2119 * Fintype.card J ≤ 10000*((∑ j, (D.parity s w j).toNat) + ∑ a, p a)

variable {D} {r : Bool} {q : ℕ} {j : J} {s : Side E → Bool}

theorem no (hs : ∀ a, s (D.wire a) = s a) (hf : D.Far s)
    (C : (D.build r q j).Retained (labels s)) :
    4238 * Fintype.card J ≤ 10000*∑ x, C.loss x := by
  let P := D.build r q j
  have hi (a : A E) : labels s (P.peer a) = labels s a := by
    change s (D.cross a).2 = s a.2; unfold cross; split <;> simp [hs]
  let w (b : Bool) (i : E) := C.read (b,i,false)
  have hw (b) (a : Side E) : C.read (b,a) = w b a.1 := by
    rcases a with ⟨i,_|_⟩
    · rfl
    · exact C.read_pair (b,i,false)
  have hx (b) (i : J) : P.odd (labels s) C.read (b,i) = (D.parity s (w b) i).toNat := by
    have he (c) : P.report (labels s) C.read (b,i) c =
        (w b (D.face.symm (i,c)).1 ^^ s (D.face.symm (i,c))) :=
      congrArg (· ^^ s (D.face.symm (i,c))) (hw b (D.face.symm (i,c)))
    unfold Network.odd; rw [he,he,he]; rfl
  have pay (b : Bool) (a : Side E) (hn : w b a.1 ≠ w b (D.wire a).1) :
      1 ≤ C.privateFee (b,a) + C.privateFee (b,D.wire a) := by
    have hd : D.wire a ≠ a := fun e => hn (by rw [e])
    have hp : P.peer (b,a) = (b,D.wire a) := by change D.cross _ = _; simp [cross,hd]
    have h := C.wire_le hi (b,a)
    rw [hp,hw,hw] at h
    simpa [show (w b a.1 ^^ w b (D.wire a).1) = true by simp [hn]] using h
  have bill (b) := hf (w b) (fun a => C.privateFee (b,a)) (pay b)
  have he := C.decode
  change (∑ i : R J, P.odd (labels s) C.read i) + (∑ a : A E, C.privateFee a) ≤ _ at he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [hx,Fintype.sum_bool] at he
  have := bill false; have := bill true; omega

omit [Fintype J] [Fintype E] in
/-- A consistent input and its switch word induce a genuine spanning 2-factor. -/
theorem legal (r : Bool) (q : ℕ) (j : J) (hs : ∀ a, s (D.wire a) = s a)
    (w : E → Bool) (hw : ∀ a, w (D.wire a).1 = w a.1) (he : ∀ i, D.parity s w i = false) :
    (D.build r q j).Legal (labels s) (fun a => w a.2.1) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro a; change (w (D.cross a).2.1 ^^ s (D.cross a).2) = (w a.2.1 ^^ s a.2)
    unfold cross; split <;> simp [hw,hs]
  · rintro ⟨b,i⟩
    let f := fun c => let a := D.face.symm (i,c); w a.1 ^^ s a
    have h : ((f none ^^ f (some false)) ^^ f (some true)) = false := he i
    change f none = (f (some false) ^^ f (some true))
    revert h; cases f none <;> cases f (some false) <;> cases f (some true) <;> decide
end Board
end LPPCP.Graphic
