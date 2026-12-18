module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Active
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Use eight cities per switch. Both ends have two ports. A mode picks
one physical port at each end. A separate input bit exchanges the
roles of those ports in the metric.
-/

abbrev Town (E : Type) (p : ℕ) := (E × Fin 8) ⊕ Fin p

namespace Town
variable {E : Type} {p : ℕ}

def node (p : ℕ) (i : E) (x : Fin 8) : Town E p := .inl (i,x)

@[simp] lemma node_eq (p : ℕ) (i j : E) (x y : Fin 8) :
    node p i x = node p j y ↔ i = j ∧ x = y := by simp [node]

def index (side mode : Bool) : Fin 8 :=
  if side then (if mode then 5 else 7) else (if mode then 2 else 0)

def pin (p : ℕ) (a : Side E) (mode : Bool) : Town E p :=
  node p a.1 (index a.2 mode)

def sideOf (x : Fin 8) : Bool := decide (4 ≤ x.val)

def locate : Town E p → Option (Side E)
  | .inl (i,x) => some (i,sideOf x)
  | .inr _ => none

@[simp] lemma side_index (b u : Bool) : sideOf (index b u) = b := by
  cases b <;> cases u <;> decide

@[simp] lemma locate_pin (p : ℕ) (a : Side E) (u : Bool) :
    locate (pin p a u) = some a := by simp [pin,node,locate]

@[simp] lemma pin_inj (p : ℕ) (a b : Side E) (u v : Bool) :
    pin p a u = pin p b v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    have hh := congrArg locate h
    simp only [locate_pin, Option.some.injEq] at hh
    subst b
    refine ⟨rfl,?_⟩
    rw [pin,pin,node_eq] at h
    have hi := h.2
    cases ha : a.2 <;> cases u <;> cases v <;> simp_all [index]
  · rintro ⟨rfl,rfl⟩
    rfl

def adjacent (x y : Fin 8) : Bool :=
  decide (x.val+1 = y.val ∨ y.val+1 = x.val ∨
    (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) ∨
    (x = 3 ∧ y = 7) ∨ (x = 7 ∧ y = 3))

lemma adjacent_symm : ∀ i j, adjacent i j = adjacent j i := by decide +kernel

def internal : Town E p → Town E p → Prop
  | .inl (i,x), .inl (j,y) => i = j ∧ adjacent x y
  | _, _ => False

@[simp] lemma internal_node (i j : E) (x y : Fin 8) :
    internal (node p i x) (node p j y) ↔ i = j ∧ adjacent x y := Iff.rfl

lemma symm {x y : Town E p} : internal x y → internal y x := by
  cases x <;> cases y <;> simp [internal]
  exact fun h h' => ⟨h.symm,(adjacent_symm _ _).trans h'⟩

def embed (p : ℕ) (i : E) : Fin 8 ↪ Town E p :=
  ⟨node p i, fun _ _ h => (node_eq _ _ _ _ _).mp h |>.2⟩

@[simp] lemma embed_apply (p : ℕ) (i : E) (x : Fin 8) : embed p i x = node p i x := rfl

def block (p : ℕ) (i : E) := univ.map (embed p i)

lemma mem_block {i : E} {x : Town E p} :
    x ∈ block p i ↔ ∃ k, node p i k = x := by simp [block]

@[simp] lemma node_mem (p : ℕ) (i j : E) (k : Fin 8) :
    node p i k ∈ block p j ↔ i = j := by simp [mem_block,eq_comm]

lemma apart {i j : E} (h : i ≠ j) : Disjoint (block p i) (block p j) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨k,rfl⟩ := mem_block.mp hx
  exact h ((node_mem _ _ _ _).mp hx')

end Town

end FixedHost.Rank.Paired
