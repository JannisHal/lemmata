module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Ports
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! Each exterior pair can read at most the signals on its two sides. -/
namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] (P : Plan J E X)
  {p : ℕ} {a c : Side E} {s : Side E → Bool}

def sameRow (a c : Side E) := P.row a = P.row c ∧ a ≠ c

lemma row_ne (h : P.sameRow a c) : a.1 ≠ c.1 :=
  fun he => h.2 (P.eq_of_row h.1 (congrArg P.color he))

def rowPort (p : ℕ) (s : Side E → Bool) (a : Side E) := pin p a (!(s a))
def privatePort (p : ℕ) (s : Side E → Bool) (a : Side E) := pin p a (s a)

def external (s : Side E → Bool) (x y : Town E p) : Prop :=
  ∃ a c : Side E,
    (x = rowPort p s a ∧ y = rowPort p s c ∧ P.sameRow a c) ∨
    (x = privatePort p s a ∧ y = privatePort p s c ∧ P.O.wire a c)

lemma swap {x y : Town E p} (h : P.external s x y) : P.external s y x := by
  rcases h with ⟨a,c,⟨rfl,rfl,hl,hn⟩|⟨rfl,rfl,he⟩⟩
  · exact ⟨c,a,.inl ⟨rfl,rfl,hl.symm,hn.symm⟩⟩
  · exact ⟨c,a,.inr ⟨rfl,rfl,P.O.symm he⟩⟩

lemma distinct {i j : E} {x y : Fin 8}
    (h : P.external s (node p i x) (node p j y)) : i ≠ j := by
  obtain ⟨a,c,he⟩ := h
  simp only [rowPort,privatePort,pin,node_eq] at he
  rcases he with ⟨⟨rfl,_⟩,⟨rfl,_⟩,hl⟩|⟨⟨rfl,_⟩,⟨rfl,_⟩,hl⟩
  · exact P.row_ne hl
  · exact P.O.wire_ne hl

def price (p : ℕ) (s : Side E → Bool) : Pricing (Town E p) := by
  classical
  exact {
    cheap x y := decide (internal x y ∨ P.external s x y)
    symm x y := by
      have hh (u v : Town E p) (h : internal u v ∨ P.external s u v) :
          internal v u ∨ P.external s v u := h.imp Town.symm (P.swap)
      exact decide_eq_decide.mpr ⟨hh x y,hh y x⟩
  }

@[simp] lemma cheap {x y : Town E p} :
    (P.price p s).cheap x y ↔ internal x y ∨ P.external s x y := by simp [price]

lemma same_block {i : E} {x y : Fin 8} :
    (P.price p s).cheap (node p i x) (node p i y) ↔ adjacent x y := by
  rw [P.cheap,internal_node]
  exact ⟨fun h => h.elim And.right (fun he => (P.distinct he rfl).elim),
    fun h => .inl ⟨rfl,h⟩⟩

lemma public_out {y : Town E p} (h : P.external s (rowPort p s a) y) :
    ∃ c, y = rowPort p s c ∧ P.sameRow a c := by
  obtain ⟨i,c,hi⟩ := h
  rcases hi with ⟨hi,rfl,he⟩|⟨hi,_,_⟩
  · have hh := (pin_inj _ _ _ _ _).mp hi
    rw [hh.1]
    exact ⟨_,rfl,he⟩
  · simp [rowPort,privatePort] at hi
    obtain ⟨rfl,hi⟩ := hi
    simp at hi

lemma private_out {y : Town E p} (h : P.external s (privatePort p s a) y) :
    ∃ c, y = privatePort p s c ∧ P.O.wire a c := by
  obtain ⟨i,c,hi⟩ := h
  rcases hi with ⟨hi,_,_⟩|⟨hi,rfl,he⟩
  · simp [rowPort,privatePort] at hi
    obtain ⟨rfl,hi⟩ := hi
    simp at hi
  · have hh := (pin_inj _ _ _ _ _).mp hi
    rw [hh.1]
    exact ⟨_,rfl,he⟩

end Plan

namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] (P : Plan J E X)
  {p : ℕ} {a c : Side E} {s : Side E → Bool}

def scope (U : Side E → Finset J) (x : Town E p) : Finset J :=
  match locate x with
  | none => ∅
  | some a => U a

lemma local_scope {x y : Town E p} {s t : Side E → Bool}
    (hx : ∀ a, locate x = some a → s a = t a)
    (hy : ∀ a, locate y = some a → s a = t a)
    (h : P.external s x y) : P.external t x y := by
  rcases h with ⟨a,c,⟨rfl,rfl,hl⟩|⟨rfl,rfl,hl⟩⟩
  · have ha := hx a (locate_pin _ _ _)
    have hc := hy c (locate_pin _ _ _)
    exact ⟨a,c,.inl ⟨by rw [rowPort,rowPort,ha],by rw [rowPort,rowPort,hc],hl⟩⟩
  · have ha := hx a (locate_pin _ _ _)
    have hc := hy c (locate_pin _ _ _)
    exact ⟨a,c,.inr ⟨by rw [privatePort,privatePort,ha],by rw [privatePort,privatePort,hc],hl⟩⟩

theorem locality {k : ℕ} (p : ℕ) (s : Cube J → Side E → Bool)
    (hr : ∀ a, ∃ U : Finset J, U.card ≤ k ∧ Local.Reads U (fun x => s x a)) :
    Local.LocalPrices (2*k) (fun x => P.price p (s x)) := by
  classical
  choose U hU h using hr
  have hc (z : Town E p) : (scope U z).card ≤ k := by
    unfold scope
    split
    · simp
    · exact hU _
  intro x y
  refine ⟨scope U x ∪ scope U y,(card_union_le _ _).trans (by
    simpa [two_mul] using Nat.add_le_add (hc x) (hc y)),?_⟩
  intro b d he
  have hl (z : Town E p) (hz : scope U z ⊆ scope U x ∪ scope U y)
      (a : Side E) (ha : locate z = some a) : s b a = s d a := by
    apply h a
    intro i hi
    exact he i (hz (by simpa [scope,ha] using hi))
  have hx := hl x subset_union_left
  have hy := hl y subset_union_right
  apply Bool.eq_iff_iff.mpr
  rw [P.cheap,P.cheap]
  exact ⟨Or.imp_right (P.local_scope hx hy),Or.imp_right
    (P.local_scope (fun i hi => (hx i hi).symm) (fun j hj => (hy j hj).symm))⟩

end Plan

end FixedHost.Rank.Paired
