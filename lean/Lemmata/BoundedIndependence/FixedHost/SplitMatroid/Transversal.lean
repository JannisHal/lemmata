module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Moments
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Place one element in each position for each possible symbol. A word
chooses one element in every position. Extra ground elements are
allowed and belong to none of the capped sets.
-/
variable {m h a k r : ℕ} {E : Type} [DecidableEq E]

abbrev Grid (m h : ℕ) := Fin m × Cube (Fin h)

variable (e : Grid m h ↪ E)

def place (x : Cube (Bits m h)) (j : Fin m) : E := e (j,block x j)

omit [DecidableEq E] in
lemma place_inj (x : Cube (Bits m h)) : Function.Injective (place e x) := by
  intro i j h
  exact congrArg Prod.fst (e.injective h)

def row (x : Cube (Bits m h)) : Finset E := univ.image (place e x)

@[simp] lemma row_card (x : Cube (Bits m h)) : (row e x).card = m := by
  rw [row,card_image_of_injective _ (place_inj e x),card_univ,Fintype.card_fin]

@[simp] lemma place_mem (x y : Cube (Bits m h)) (j : Fin m) :
    place e x j ∈ row e y ↔ block x j = block y j := by
  simp [row,place,eq_comm]

lemma row_inter (x y : Cube (Bits m h)) :
    (row e x ∩ row e y).card = (same x y).card := by
  have he : row e x ∩ row e y = (same x y).image (place e x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hx,hy⟩ := mem_inter.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(place_mem e x y j).mp hy⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        (place_mem e x y j).mpr (mem_filter.mp hj).2⟩
  rw [he,card_image_of_injective _ (place_inj e x)]

namespace Good
variable {A : Family m h} (G : Good A k a)

def rules (hr : a+m ≤ r+r) : Rules E (Input m) where
  rank := m
  flat x := row e (low A x)
  cap _ := r
  separate x y hxy := by
    rw [row_inter]
    exact (Nat.add_le_add_right (G.agree (faithful.ne hxy)).le _).trans hr

lemma basis (hr : a+m ≤ r+r) (ha : a ≤ r) (y : Input m) :
    (G.rules e hr).Base (row e (high A y)) := by
  refine ⟨row_card _ _,?_⟩
  intro x
  change (row e (high A y) ∩ row e (low A x)).card ≤ r
  rw [inter_comm,row_inter]
  exact (G.agree (apart x y)).le.trans ha

lemma exists_base (hr : a+m ≤ r+r) (ha : a ≤ r) :
    ∃ B, (G.rules e hr).Base B :=
  ⟨_,G.basis e hr ha ∅⟩

end Good

end FixedHost.Rank.SplitMatroid
