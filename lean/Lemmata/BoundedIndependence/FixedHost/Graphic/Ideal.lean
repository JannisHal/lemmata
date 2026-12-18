module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.OrderRail
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue

/-!
Use two wire letters in between successive rows. At a row, the
three switch letters and the two rail letters are pairwise distinct.
No vertex of the projection needs a comparison between a wire and
a rail at the same end of a switch.
-/
def west : Letter := (0,true)
def east : Letter := (1,true)

variable {J H : Type} [Group H] {g : ℕ} {A : Alphabet H g}
    {f : J → H} {p : Equiv.Perm J}

def Ideal (A : Alphabet H g) (f : J → H) (p : Equiv.Perm J) : Prop :=
  ∀ j, f (p j) = f j * A.step west * A.step east

lemma Ideal.back (h : Ideal A f p) (j : J) :
    f j * A.step east = f (p.symm j) * A.step west := by
  have he := h (p.symm j)
  rw [p.apply_symm_apply] at he
  rw [he,mul_assoc _ (A.step east),A.twice,mul_one]

lemma Ideal.large (h : Ideal A f p) (S : Finset J) (hs : S.Nonempty) (ht : Stable p S) :
    g ≤ 2*S.card := by
  classical
  let m := fun j => f j * A.step west
  let Z := S.image f ∪ S.image m
  have h₁ (j : J) (hj : j ∈ S) : f j ∈ Z :=
    mem_union_left _ (mem_image_of_mem _ hj)
  have h₂ (j : J) (hj : j ∈ S) : f j * A.step west ∈ Z :=
    mem_union_right _ (mem_image_of_mem m hj)
  have hc : Spans A Z := by
    intro z hz
    refine ⟨west,east,by decide,?_⟩
    rcases mem_union.mp hz with hu|hu
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact ⟨h₂ _ hj,by rw [h.back]; exact h₂ _ ((ht.symm _).mpr hj)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      unfold m
      exact ⟨by rw [mul_assoc,A.twice,mul_one]; exact h₁ _ hj,
        by rw [← h j]; exact h₁ _ ((ht j).mpr hj)⟩
  have he := hc.large (show Z.Nonempty from ⟨_,h₁ _ hs.choose_spec⟩)
  have hh : Z.card ≤ S.card+S.card := (card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)
  omega

theorem Ideal.join [Fintype J] [DecidableEq J] [Nonempty J] (h : Ideal A f p) :
    ∃ r : Equiv.Perm J, Single r ∧ g*(∑ i, changed p r i) ≤ 4*Fintype.card J :=
  join_rail h.large

end FixedHost.Rank.Graphic
