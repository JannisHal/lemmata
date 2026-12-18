module

public import Lemmata.BoundedIndependence.FixedHost.Permissions
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Exact tolls of the internal switch edges and all types of row link.
    The price list is the same one as in the arbitrary-tour bound. -/
namespace FixedHost.Blueprint
open Finset City
noncomputable section
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J] [Nonempty J]
    (A : Ordered V J) (p : ℕ) (b : J → Bool)

lemma internal (j : J) (i : V) :
    let a := point A p j i
    let e := (price A p b).extra
    e (a 0) (a 1) = 0 ∧ e (a 1) (a 2) = 0 ∧ e (a 2) (a 3) = 0 ∧
    e (a 3) (a 4) = 0 ∧ e (a 4) (a 5) = 0 ∧ e (a 5) (a 6) = 0 ∧
    e (a 6) (a 7) = 0 ∧ e (a 0) (a 4) = 0 ∧ e (a 3) (a 7) = 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    apply price_zero <;> apply at_site <;> simp [Tile.permits,tile,point]

lemma cc (j : J) (i v : V) :
    (price A p b).extra (point A p j i 2) (point A p j v 2) = 0 := by
  apply price_zero <;> apply at_site <;>
    simp [Tile.permits,tile,point,contact_iff]

lemma dd (j : J) (i v : V) :
    (price A p b).extra (point A p j i 5) (point A p j v 5) = 0 := by
  apply price_zero <;> apply at_site <;>
    simp [Tile.permits,tile,point,contact_iff]

lemma co (j : J) (i : V) :
    (price A p b).extra (point A p j i 2) (out j) = 0 := by
  apply price_zero
  · apply at_site
    simp [Tile.permits,tile,point]
  · apply at_out
    simp [point,contact_iff]

lemma uo (j : J) : (price A p b).extra (u j) (out j) = mismatch (b j) false := by
  cases hb : b j
  · change _ = 0
    apply price_zero
    · simp [at_u,hb,contact_iff]
    · apply at_out; simp
  · change _ = 1
    apply price_one
    simp [at_u,hb]

lemma uc (j : J) (i : V) :
    (price A p b).extra (u j) (point A p j i 2) = mismatch (b j) false := by
  cases hb : b j
  · change _ = 0
    apply price_zero
    · simp [at_u,hb,point,contact_iff]
    · apply at_site; simp [Tile.permits,tile,point]
  · change _ = 1
    apply price_one
    simp [at_u,hb,point,contact_iff]

lemma ud (j : J) (i : V) :
    (price A p b).extra (u j) (point A p j i 5) = mismatch (b j) true := by
  cases hb : b j
  · change _ = 1
    apply price_one
    simp [at_u,hb,point,contact_iff]
  · change _ = 0
    apply price_zero
    · simp [at_u,hb,point,contact_iff]
    · apply at_site; simp [Tile.permits,tile,point]

lemma gu (j : J) : (price A p b).extra (City.guard (some j)) (u j) = 0 := by
  apply price_zero
  · exact at_guard A p b _ _ (Or.inr rfl)
  · simp [at_u,contact_iff]

lemma bg (k : Option J) :
    (price A p b).extra (back A p k) (City.guard ((circle J).next k)) = 0 := by
  apply price_zero
  · cases k with
    | none => exact at_gate A p b _ _
    | some j => exact at_out A p b j _ (Or.inl rfl)
  · exact at_guard A p b _ _ (Or.inl (by simp))

lemma to_before {j : J} {i : V} (hi : i ∈ A.vars j) :
    allow A p b (point A p j i 0) (before A p j i) := by
  apply at_site
  simp only [Tile.permits,tile,index_val A hi]
  simp [point]

lemma to_after {j : J} {i : V} (hi : i ∈ A.vars j) :
    allow A p b (point A p j i 7) (after A p j i) := by
  apply at_site
  simp only [Tile.permits,tile,index_val A hi]
  simp [point]

lemma route_link (v : V) (a k : Option J) (he : (wire A v).next a = k)
    (ha : ∀ i, a = some i → v ∈ A.vars i) (hk : ∀ j, k = some j → v ∈ A.vars j) :
    (price A p b).extra (startAt A p v a) (endAt A p v k) = 0 := by
  apply price_zero
  · cases a with
    | none => exact at_gate A p b _ _
    | some i =>
      rw [← he]
      exact to_after A p b (ha i rfl)
  · have hs : (wire A v).next.symm k = a := by rw [← he]; simp
    cases k with
    | none => exact at_gate A p b _ _
    | some j =>
      rw [← hs]
      exact to_before A p b (hk j rfl)

end
end FixedHost.Blueprint
