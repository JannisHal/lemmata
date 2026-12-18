module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Closed

/-! A row-graph girth criterion expressed by peeling: on every nonempty
small row set, some row has at most one surviving incident dart. Cut links
are charged separately. This formulation also counts parallel edges. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic.Network
open Core
variable {A R : Type} {P : Network A R} {s w : A → Bool} {S : Finset P.V}

namespace Trace
variable (h : P.Trace s w S)
include h

lemma gate_more {j : R} {b : Bool} (hg : P.Hit S (gate j b)) :
    P.Hit S (gate j (!b)) ∨ ∃ c, P.Present S (P.side j c) := by
  cases hb : P.both s w j with
  | true => exact .inl ((h.paired_gate _ hb).mp hg)
  | false =>
    have ht := (h.to_gate b hb).mp hg
    cases hr : P.report s w j (some b) with
    | true => exact .inr ⟨_,(h.reported hr).mpr ht⟩
    | false =>
      have hn := (h.through_center b (.inl hr)).mp ht
      cases he : P.report s w j none with
      | true => exact .inr ⟨_,(h.reported he).mpr hn⟩
      | false =>
        have hp := h.ok.even j
        have ho : P.report s w j (some (!b)) = false := by
          cases b <;> simp_all
        exact .inl ((h.to_gate (!b) hb).mpr ((h.through_center _ (.inl ho)).mpr hn))

lemma switch_more {j : R} {c : Color} (hp : P.Present S (P.side j c)) :
    P.Present S (P.peer (P.side j c)) ∨ (∃ b, P.Hit S (gate j b)) ∨
    ∃ d, d ≠ c ∧ P.Present S (P.side j d) := by
  cases hr : P.report s w j c with
  | false => exact .inl ((h.wire (by simpa [Frame.report] using hr)).mp hp)
  | true =>
    have ht := (h.reported hr).mp hp
    right; cases c with
    | none =>
      have he := h.ok.even j
      have hb : P.both s w j = false := by
        unfold Frame.both; rw [hr] at he; revert he
        cases P.report s w j (some false) <;> cases P.report s w j (some true) <;> decide
      have ha : ∃ b, P.report s w j (some b) = false := by
        unfold Frame.both at hb
        cases h₀ : P.report s w j (some false) <;> cases h₁ : P.report s w j (some true)
        · exact ⟨false,h₀⟩
        · exact ⟨false,h₀⟩
        · exact ⟨true,h₁⟩
        · simp [h₀,h₁] at hb
      obtain ⟨b,hb'⟩ := ha
      exact .inl ⟨b,(h.to_gate b hb).mpr ((h.through_center b (.inl hb')).mpr ht)⟩
    | some b =>
      cases hb : P.both s w j with
      | false => exact .inl ⟨b,(h.to_gate b hb).mpr ht⟩
      | true =>
        have ho : P.report s w j (some (!b)) = true := by cases b <;> simp [Frame.both] at hb <;> simp [hb]
        exact .inr ⟨some (!b),by simp,(h.reported ho).mpr
          ((h.through_center _ (.inr hb)).mpr ((h.through_center b (.inr hb)).mp ht))⟩
end Trace

abbrev Dart := Bool ⊕ Color × Bool
variable (P)

def toRow (j : R) : Dart → R
  | .inl true => P.next j
  | .inl false => P.next.symm j
  | .inr (c,false) => (P.face (P.pair (P.side j c))).1
  | .inr (c,true) => (P.face (P.peer (P.side j c))).1

def clean (cut : Finset (Link A R)) (j : R) : Dart → Prop
  | .inl true => .inr j ∉ cut
  | .inl false => .inr (P.next.symm j) ∉ cut
  | .inr (_,false) => True
  | .inr (c,true) => .inl (P.side j c) ∉ cut

def Thin (cut : Finset (Link A R)) (g : ℕ) := ∀ T : Finset R, T.Nonempty → T.card < g →
  ∃ j ∈ T, ∀ a b, P.clean cut j a → P.toRow j a ∈ T → P.clean cut j b → P.toRow j b ∈ T → a = b

def mark : Link A R → P.V
  | .inl a => P.atCore (pin a false)
  | .inr j => P.atCore (gate j true)

def rowOf : P.V → Option R
  | .inl (.pin a _) => some (P.face a).1
  | .inl (.gate j _) => some j
  | _ => none

variable [Fintype R]
def visited (S : Finset P.V) := univ.filter (P.Active S)

lemma visited_le : (P.visited S).card ≤ S.card := by
  let E : R ↪ Option R := ⟨some,Option.some_injective R⟩
  have hs : (P.visited S).map E ⊆ S.image P.rowOf := by
    intro j hj; obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    rcases (mem_filter.mp hi).2 with ⟨c,hc⟩|⟨b,hb⟩
    · exact mem_image.mpr ⟨_,hc,by simp [E,rowOf]⟩
    · exact mem_image.mpr ⟨_,hb,rfl⟩
  exact (card_map ..).symm.le.trans ((card_le_card hs).trans card_image_le)

variable {P} {cut : Finset (Link A R)} {g : ℕ}
namespace Trace
variable (h : P.Trace s w S)
include h

omit h in
lemma seen {a : A} (ha : P.Present S a) : (P.face a).1 ∈ P.visited S :=
  mem_filter.mpr ⟨mem_univ _,.inl ⟨(P.face a).2,by simpa using ha⟩⟩

lemma follow {j : R} {b : Bool} (hh : P.Hit S (gate j b)) : P.toRow j (.inl b) ∈ P.visited S := by
  cases b
  · have hh' : P.Hit S (gate (P.next.symm j) true) := (h.guard _).mpr (by simpa using hh)
    exact mem_filter.mpr ⟨mem_univ _,.inr ⟨true,hh'⟩⟩
  · exact mem_filter.mpr ⟨mem_univ _,.inr ⟨false,(h.guard _).mp hh⟩⟩

omit [Fintype R] in
lemma clear {j : R} {b : Bool} (hn : ∀ l ∈ cut, P.mark l ∉ S) (hh : P.Hit S (gate j b)) :
    P.clean cut j (.inl b) := by
  cases b
  · exact fun he => hn (.inr (P.next.symm j)) he ((h.guard _).mpr (by simpa using hh))
  · exact fun he => hn (.inr j) he hh

lemma large (thin : P.Thin cut g) (hs : S.Nonempty) (hn : ∀ l ∈ cut, P.mark l ∉ S) : g ≤ S.card := by
  by_contra! hsmall
  obtain ⟨i,hi⟩ := h.nonempty hs
  obtain ⟨j,hj,huniq⟩ := thin (P.visited S) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    (P.visited_le.trans_lt hsmall)
  have turn (c : Color) (hc : P.Present S (P.side j c)) : P.toRow j (.inr (c,false)) ∈ P.visited S :=
    seen ((h.switch _).mp hc)
  rcases (mem_filter.mp hj).2 with ⟨c,hc⟩|⟨b,hb⟩
  · have only := huniq (.inr (c,false))
    rcases h.switch_more hc with he|⟨b,hb⟩|⟨d,hne,hd⟩
    · have eq := only (.inr (c,true)) trivial (turn c hc) (fun hd => hn (.inl (P.side j c)) hd hc) (seen he)
      simp at eq
    · exact Sum.inr_ne_inl (only (.inl b) trivial (turn c hc) (h.clear hn hb) (h.follow hb))
    · exact hne (congrArg Prod.fst (Sum.inr.inj (only (.inr (d,false)) trivial (turn c hc) trivial (turn d hd)))).symm
  · rcases h.gate_more hb with he|⟨c,hc⟩
    · have eq := huniq (.inl b) (.inl (!b)) (h.clear hn hb) (h.follow hb) (h.clear hn he) (h.follow he)
      simp at eq
    · exact Sum.inl_ne_inr (huniq (.inl b) (.inr (c,false)) (h.clear hn hb) (h.follow hb) trivial (turn c hc))
end Trace

def charge (P : Network A R) (cut : Finset (Link A R)) (g : ℕ) (x : P.V) :=
  1 + if x ∈ cut.image P.mark then g else 0

theorem cover (thin : P.Thin cut g) (h : P.Trace s w S) (hs : S.Nonempty) : g ≤ ∑ x ∈ S, P.charge cut g x := by
  by_cases hn : ∀ l ∈ cut, P.mark l ∉ S
  · exact (h.large thin hs hn).trans ((card_eq_sum_ones S).le.trans
      (sum_le_sum (fun x _ => Nat.le_add_right _ _)))
  push Not at hn; obtain ⟨l,hl,hS⟩ := hn
  have he : g ≤ P.charge cut g (P.mark l) := by simp [charge,mem_image_of_mem P.mark hl]
  exact he.trans (single_le_sum (fun _ _ => Nat.zero_le _) hS)

theorem budget [Fintype A] : (∑ x, P.charge cut g x) ≤ Fintype.card P.V + cut.card*g := by
  simp only [charge,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card_image_le) _
end LPPCP.Graphic.Network
