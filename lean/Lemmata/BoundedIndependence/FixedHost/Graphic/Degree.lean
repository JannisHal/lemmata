module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Sides
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Stretching preserves the exact degree at an old singleton.
At all other vertices of a cubic instance the two path edges
and one chord are distinct.
-/
variable {V : Type} {G : SimpleGraph V}

def DegreeAt (G : SimpleGraph V) (x : V) (n : ℕ) : Prop :=
  ∃ U : Finset V, U.card = n ∧ ∀ y, G.Adj x y ↔ y ∈ U

def Cubic (G : SimpleGraph V) : Prop := ∀ i, DegreeAt G i 3

lemma Cubic.le_three (h : Cubic G) : AtMostThree G := by
  intro i
  obtain ⟨U,hu,he⟩ := h i
  exact ⟨U,hu.le,fun j h => (he j).mp h⟩

namespace Stretch
variable {P : Stretch V} {x y : P.City}

lemma opposite (h : P.EvenLengths) (hx : 0 < P.gap x.1) :
    ∃! y, P.Chord x y := by
  obtain ⟨k,hk,hg⟩ := h _ hx
  have ha := x.2.isLt
  by_cases hh : x.2.val < k
  · let z : P.City := ⟨x.1,⟨x.2.val+k,by omega⟩⟩
    have hz : z.2.val = x.2.val+k := rfl
    refine ⟨z,⟨rfl,k,hk,hg,.inl hz.symm⟩,?_⟩
    rintro y ⟨he,l,hl,hg',hy⟩
    exact P.ext he.symm (by omega)
  · let z : P.City := ⟨x.1,⟨x.2.val-k,by omega⟩⟩
    have hz : z.2.val = x.2.val-k := rfl
    refine ⟨z,⟨rfl,k,hk,hg,.inr (by omega)⟩,?_⟩
    rintro y ⟨he,l,hl,hg',hy⟩
    have := congrArg P.gap he
    have := y.2.isLt
    exact P.ext he.symm (by omega)

variable [DecidableEq V] {b : Bool}

lemma new_edge (h : P.Chord x y) : ¬ (P.graph G false).Adj x y := by
  obtain ⟨he,k,hk,_,ha⟩ := h
  rintro (⟨h,_⟩|⟨_,h⟩|⟨h,_⟩)
  · exact h.ne he
  · omega
  · cases h

lemma large (f : P.Fits G) (hx : 0 < P.gap x.1)
    (hb : b = true → P.EvenLengths) : DegreeAt (P.graph G b) x (if b then 3 else 2) := by
  cases b
  · exact path_two f hx
  · obtain ⟨U,hu,he⟩ := path_two f hx
    obtain ⟨y,hy,hy'⟩ := opposite (hb rfl) hx
    have hn : y ∉ U := fun h => new_edge hy ((he y).mpr h)
    refine ⟨insert y U,by simp [hn,hu],?_⟩
    intro z
    rw [mem_insert,← he]
    constructor
    · rintro (h|h|⟨_,h⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl (hy' _ h)
    · rintro (rfl|h)
      · exact .inr (.inr ⟨rfl,hy⟩)
      · exact P.monotone le_rfl h

lemma small {n : ℕ} (hx : P.gap x.1 = 0) (h : DegreeAt G x.1 n) :
    DegreeAt (P.graph G b) x n := by
  obtain ⟨U,hu,he⟩ := h
  have hi : Function.Injective (fun j => P.port j x.1) :=
    fun _ _ h => congrArg Sigma.fst h
  refine ⟨U.image (fun j => P.port j x.1),by rw [card_image_of_injective _ hi,hu],?_⟩
  intro y
  rw [P.tiny hx,he,mem_image]
  constructor
  · exact fun h => ⟨_,h.1,h.2.symm⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨hj,rfl⟩

theorem cubic (f : P.Fits G) (h : P.EvenLengths)
    (hg : ∀ i, P.gap i = 0 → DegreeAt G i 3) : Cubic (P.graph G true) := by
  intro x
  by_cases hx : P.gap x.1 = 0
  · exact small hx (hg _ hx)
  · exact large f (Nat.pos_of_ne_zero hx) (fun _ => h)

theorem subcubic (f : P.Fits G) (hg : AtMostThree G)
    (hb : b = true → P.EvenLengths) : AtMostThree (P.graph G b) := by
  intro x
  by_cases hx : P.gap x.1 = 0
  · obtain ⟨U,hu,he⟩ := hg x.1
    refine ⟨U.image (fun j => P.port j x.1),card_image_le.trans hu,?_⟩
    intro y hy
    obtain ⟨ha,he'⟩ := (P.tiny hx).mp hy
    exact mem_image.mpr ⟨_,he _ ha,he'.symm⟩
  · obtain ⟨U,hu,he⟩ := large f (Nat.pos_of_ne_zero hx) hb
    exact ⟨U,by rw [hu]; split <;> decide,fun _ hy => (he _).mp hy⟩

end Stretch

end FixedHost.Rank.Graphic
