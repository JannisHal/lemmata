module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Core of the paired-switch graphic construction. `A` consists of switch
sides, `R` of rows (in both copies). The two forced internal switch paths and
the guarded row links are inserted separately. Only a matching changes with
the labels. The row ordering on each copy need not depend on the input. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic

abbrev Color := Option Bool

inductive Core (A R : Type) where
  | pin (a : A) (b : Bool)
  | hub (a : A)
  | tap (j : R) (c : Color)
  | gate (j : R) (b : Bool)
  deriving Fintype

structure Frame (A R : Type) where
  pair : A → A
  swap : Function.Involutive pair
  diff : ∀ a, pair a ≠ a
  peer : A → A
  mates : Function.Involutive peer
  apart : ∀ a, peer a ≠ a
  face : A ≃ R × Color
  next : Equiv.Perm R

namespace Frame
open Core
variable {A R : Type} (P : Frame A R)

abbrev side (j : R) (c : Color) := P.face.symm (j,c)
abbrev outlet (a : A) : Core A R := tap (P.face a).1 (P.face a).2
abbrev back (s : A → Bool) (j : R) (c : Color) : Core A R := pin (P.side j c) (!(s (P.side j c)))

def center (a : A) (b : Bool) := if b then a else P.pair a

def dest (s : A → Bool) (a : A) : Core A R := pin (P.peer a) (s (P.peer a))

def external (s : A → Bool) (a : A) (b : Bool) := if b = s a then P.dest s a else P.outlet a

/-- Labels select which of the two ends of a forced path is the private pin. -/
def base (s : A → Bool) : Core A R → Finset (Core A R)
  | .pin a b => {hub (P.center a b),P.external s a b}
  | .hub a => {hub (P.pair a),pin a true,pin (P.pair a) false}
  | .tap j none => {tap j (some false),tap j (some true),P.back s j none}
  | .tap j (some b) => {tap j none,gate j b,P.back s j (some b)}
  | .gate j b => {gate j (!b),tap j (some b)}

@[simp] lemma swap_pair (a : A) : P.pair (P.pair a) = a := P.swap a
@[simp] lemma swap_peer (a : A) : P.peer (P.peer a) = a := P.mates a
@[simp] lemma face_side (j : R) (c : Color) : P.face (P.side j c) = (j,c) := P.face.apply_symm_apply _
@[simp] lemma side_face (a : A) : P.side (P.face a).1 (P.face a).2 = a := P.face.symm_apply_apply _
@[simp] lemma external_on (s : A → Bool) (a : A) : P.external s a (s a) = P.dest s a := by simp [external]
@[simp] lemma external_off (s : A → Bool) (a : A) : P.external s a (!(s a)) = P.outlet a := by simp [external]

lemma back_mem (s : A → Bool) (j : R) (c : Color) : P.back s j c ∈ P.base s (.tap j c) := by
  cases c <;> simp [base]

lemma private_mem (s : A → Bool) (a : A) : P.dest s a ∈ P.base s (.pin a (s a)) := by simp [base]

lemma row_mem (s : A → Bool) (j : R) (c : Color) : tap j c ∈ P.base s (P.back s j c) := by
  simp [base,outlet]

lemma base_symm (s : A → Bool) {x y : Core A R} (h : y ∈ P.base s x) : x ∈ P.base s y := by
  cases x with
  | pin a b =>
    rw [base,mem_insert,mem_singleton] at h; rcases h with rfl|rfl
    · cases b <;> simp [base,center]
    · rcases Bool.eq_or_eq_not b (s a) with rfl|rfl
      · simp [dest,base]
      · rw [external_off]; simpa [back,outlet] using P.back_mem s (P.face a).1 (P.face a).2
  | hub a =>
    simp only [base,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> simp [base,center]
  | gate j b =>
    simp only [base,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [base]
  | tap j c =>
    cases c with
    | none =>
      simp only [base,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · simp [base]
      · simp [base]
      · exact P.row_mem ..
    | some b =>
      simp only [base,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · cases b <;> simp [base]
      · simp [base]
      · exact P.row_mem ..

lemma base_irrefl (s : A → Bool) (x : Core A R) : x ∉ P.base s x := by
  cases x with
  | pin a b => rcases Bool.eq_or_eq_not b (s a) with rfl|rfl <;> simp [base,dest,outlet,(P.apart a).symm]
  | hub a => simp [base,(P.diff a).symm]
  | gate j b => simp [base]
  | tap j c => cases c <;> simp [base,back]

def exposed : Core A R → ℕ
  | .pin .. | .gate .. => 1
  | _ => 0

lemma base_degree (s : A → Bool) (x : Core A R) : (P.base s x).card + exposed x = 3 := by
  cases x with
  | pin a b => rcases Bool.eq_or_eq_not b (s a) with rfl|rfl <;> simp [base,exposed,dest,outlet]
  | hub a => simp [base,exposed]
  | gate j b => simp [base,exposed]
  | tap j c => cases c <;> simp [base,back,exposed]

/-- Exactly the exposed vertices have one additional neighbor on a path. -/
def port : A ⊕ R → Bool → Core A R
  | .inl a, b => pin a b
  | .inr j, false => gate j true
  | .inr j, true => gate (P.next j) false

def exit : Core A R → Option ((A ⊕ R) × Bool)
  | .pin a b => some (.inl a,b)
  | .gate j true => some (.inr j,false)
  | .gate j false => some (.inr (P.next.symm j),true)
  | _ => none

@[simp] lemma exit_port (l : A ⊕ R) (b : Bool) : P.exit (P.port l b) = some (l,b) := by
  cases l <;> cases b <;> simp [port,exit]

lemma exit_iff (x : Core A R) (l : A ⊕ R) (b : Bool) : P.exit x = some (l,b) ↔ x = P.port l b := by
  constructor
  · intro h; cases x with
    | pin a k => simp only [exit,Option.some.injEq,Prod.mk.injEq] at h; rw [← h.1,← h.2]; rfl
    | gate j k => cases k <;> simp only [exit,Option.some.injEq,Prod.mk.injEq] at h <;>
        rw [← h.1,← h.2] <;> simp [port]
    | _ => simp [exit] at h
  · rintro rfl; exact P.exit_port _ _

lemma port_ne (l : A ⊕ R) : P.port l false ≠ P.port l true := by
  intro h; have := congrArg P.exit h; simp at this

/-- A fixed list of at most four candidate core neighbors over **all** inputs. -/
def options : Core A R → Finset (Core A R)
  | .pin a b => {hub (P.center a b),pin (P.peer a) false,pin (P.peer a) true,P.outlet a}
  | .tap j none => {tap j (some false),tap j (some true),pin (P.side j none) false,pin (P.side j none) true}
  | .tap j (some b) => {tap j none,gate j b,pin (P.side j (some b)) false,pin (P.side j (some b)) true}
  | x => P.base (fun _ => false) x

lemma options_card (x : Core A R) : (P.options x).card ≤ 4 := by
  have h (a b c d : Core A R) : ({a,b,c,d} : Finset _).card ≤ 4 := by
    have := card_insert_le a {b,c,d}; have := card_insert_le b {c,d}; have := card_insert_le c {d}
    have := card_singleton d; omega
  cases x with
  | hub a => simp [options,base]
  | gate j b => simp [options,base]
  | pin a b => exact h ..
  | tap j c => cases c <;> exact h ..

lemma candidates (s : A → Bool) (x : Core A R) : P.base s x ⊆ P.options x := by
  cases x with
  | pin a b =>
    cases he : s (P.peer a) <;> by_cases h : b = s a <;> simp [base,options,external,dest,he,h]
  | tap j c =>
    cases c with
    | none => cases h : s (P.side j none) <;> simp [base,options,back,h]
    | some b => cases h : s (P.side j (some b)) <;> simp [base,options,back,h]
  | hub a => exact Subset.rfl
  | gate j b => exact Subset.rfl

def reads : Core A R → Finset A
  | .pin a _ => {a,P.peer a}
  | .tap j c => {P.side j c}
  | _ => ∅

lemma reads_card (x : Core A R) : (P.reads x).card ≤ 2 := by
  cases x with
  | pin a _ => simp [reads,(P.apart a).symm]
  | _ => simp [reads]

lemma local_base (x : Core A R) {s t : A → Bool} (h : ∀ a ∈ P.reads x, s a = t a) :
    P.base s x = P.base t x := by
  cases x with
  | pin a b => simp only [base,external,dest,h a (by simp [reads]),h (P.peer a) (by simp [reads])]
  | tap j c => have he := h (P.side j c) (by simp [reads]); cases c <;> simp [base,back,he]
  | _ => rfl
end Frame
end LPPCP.Graphic
