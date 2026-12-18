module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Stack

/-! Project the doubled row graph to the eight-letter lift. A free private
end or a changed guard successor is charged in full. For all other links
peeling follows from the reduced-word stack, even on the two copies. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic.Board
open Network (Dart Link)
variable {J E : Type} (D : Board J E) {g : ℕ}

def cuts (L : Finset (Side E)) (U : Finset J) : Finset (Link (A E) (R J)) :=
  ((univ ×ˢ L).map Function.Embedding.inl) ∪ ((univ ×ˢ U).map Function.Embedding.inr)

lemma cuts_le (L : Finset (Side E)) (U : Finset J) : (cuts L U).card ≤ 2*L.card+2*U.card := by
  unfold cuts; apply (card_union_le _ _).trans; simp

def letter (t : Bool) : Dart → Dart
  | .inl b => .inl (if b then t else !t)
  | .inr a => .inr a

lemma distinct (t : Bool) : Function.Injective (letter t) := by
  rintro (a|a) (b|b) he <;> simp [letter] at he ⊢
  · cases a <;> cases b <;> simp_all
  · exact he

structure Lift (L : Finset (Side E)) (U : Finset J) (coord : J → Stack.H g) (t : J → Bool) : Prop where
  turn : ∀ a, coord (D.face (a.1,!a.2)).1 = coord (D.face a).1 * Stack.step g (.inr ((D.face a).2,false))
  mate : ∀ a, a ∉ L → D.wire a ≠ a ∧
    coord (D.face (D.wire a)).1 = coord (D.face a).1 * Stack.step g (.inr ((D.face a).2,true))
  ahead : ∀ i, i ∉ U → coord (D.order.val i) = coord i * Stack.step g (.inl (t i))
  back : ∀ i, D.order.val.symm i ∉ U →
    coord (D.order.val.symm i) = coord i * Stack.step g (.inl (!(t i)))

variable {D} {L : Finset (Side E)} {U : Finset J} {coord : J → Stack.H g} {t : J → Bool}
  (h : D.Lift L U coord t) (r : Bool) (q : ℕ) (j : J)
include h

lemma Lift.transition (i : R J) (a : Dart) (hc : (D.build r q j).clean (cuts L U) i a) :
    coord ((D.build r q j).toRow i a).2 = coord i.2 * Stack.step g (letter (t i.2) a) := by
  rcases i with ⟨b,i⟩
  rcases a with (_|_)|⟨c,_|_⟩
  · apply h.back i; intro hi; apply hc; simp [cuts,hi,build,double]
  · apply h.ahead i; intro hi; apply hc; simp [cuts,hi]
  · have hh := h.turn (D.face.symm (i,c)); rw [D.face.apply_symm_apply] at hh
    exact hh
  · let x := D.face.symm (i,c)
    have hx : x ∉ L := by
      intro he; apply hc; change Sum.inl (b,x) ∈ cuts L U; simp [cuts,he]
    obtain ⟨hne,hh⟩ := h.mate x hx
    have he : D.face x = (i,c) := D.face.apply_symm_apply _
    rw [he] at hh
    change coord (D.face (D.cross (b,x)).2).1 = coord i * Stack.step g (.inr (c,true))
    rw [show D.cross (b,x) = (b,D.wire x) by simp [cross,hne]]
    exact hh

variable [Fintype J] [Fintype E]

omit [Fintype J] [Fintype E] in
theorem Lift.thin : (D.build r q j).Thin (cuts L U) g := by
  intro T hn hl
  by_contra! hbad
  apply hl.not_ge
  apply Stack.grow (fun i : R J => coord i.2) T hn
  intro i hi
  obtain ⟨a,b,ha,ha',hb,hb',hne⟩ := hbad i hi
  exact ⟨_,_,fun eq => hne (distinct (t i.2) eq),⟨_,ha',h.transition r q j i a ha⟩,
    ⟨_,hb',h.transition r q j i b hb⟩⟩

/-- The extra factor of two for ends in opposite copies is included. This
bound charges one unit even to padded vertices. -/
theorem Lift.yes {s w : A E → Bool} (he : (D.build r q j).Legal s w)
    (hg : 100000000 ≤ g) (hL : 1000000*L.card ≤ 6*Fintype.card J)
    (hU : U.card*g ≤ Fintype.card J) (hs : Fintype.card (D.build r q j).V ≤ 61*Fintype.card J) :
    ∃ (F : Factor ((D.build r q j).graph s)) (p : (D.build r q j).V → ℕ),
      (∀ S : Finset _, S.Nonempty → F.Closed S → g ≤ ∑ x ∈ S, p x) ∧
      500000*(∑ x, p x) ≤ 7*Fintype.card J*g := by
  let P := D.build r q j
  refine ⟨P.factor s w he,P.charge (cuts L U) g,?_,?_⟩
  · intro S hn hc; exact Network.cover (h.thin r q j) ⟨he,hc⟩ hn
  · have hz := Nat.mul_le_mul_right g hL
    have hy := Nat.mul_le_mul_left (Fintype.card J) hg
    apply (Nat.mul_le_mul_left 500000 (Network.budget (P := P) (cut := cuts L U) (g := g))).trans
    have hx := Nat.mul_le_mul_right g (cuts_le L U)
    change Fintype.card P.V ≤ _ at hs
    linarith only [hs,hz,hy,hx,hU,Nat.zero_le (Fintype.card J)]
end LPPCP.Graphic.Board
