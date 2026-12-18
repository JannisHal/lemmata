module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Midpoints
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue
namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)

/-!
The private mate carries the same bit. For a fixed terminal, its
private neighbor is therefore fixed whenever it has the private role.
The union of all graphs for legal labels has degree at most four.
-/
variable {F s}

lemma private_signal {w : Cube J} (hs : F.P.Signals w s) (b : Bool) (a : Side E) :
    s (mate F.P.O b a).2 = s a := by
  rcases mate_cases F.P.O b a with ⟨d,h,he⟩|⟨_,he⟩
  · rw [he]
    exact (hs.2 h).symm
  · rw [he]

lemma choices {w : Cube J} (hs : F.P.Signals w s) (b : Bool) (a : Side E) (k : Bool) :
    F.target s b a k =
      if k = s a then pin (mate F.P.O b a).1 (mate F.P.O b a).2 k else F.contact b a := by
  simp only [target,peer,private_signal hs]
  split
  · rename_i h
    rw [h]
  · rfl

variable (F) {σ : Cube J → Side E → Bool} (hs : ∀ z, F.P.Signals z (σ z))

omit [DecidableEq E] in
lemma card_KS (x : Fin 8) :
    (univ.filter fun y => Town.adjacent x y).card ≤ if terminal x then 2 else 3 := by
  revert x
  decide +kernel

lemma four_row (b : Bool) (j : J) (x : Fin 5) :
    ∃ U : Finset (Venue J E), U.card ≤ 4 ∧
      ∀ (t : Side E → Bool) y, (F.net t).Adj (row b j x) y → y ∈ U := by
  classical
  let T := (univ.filter fun y => polygon x y).image (row (E := E) b j)
  have hc : ∀ x, (univ.filter fun y => polygon x y).card = 2 := by decide +kernel
  have ht : T.card ≤ 2 := card_image_le.trans (hc _).le
  have ha : ∃ U : Finset (Venue J E), U.card ≤ 2 ∧ ∀ t, F.ray t b j x ∈ U := by
    rcases row_cases x with rfl|rfl|⟨c,rfl⟩
    · exact ⟨{Venue.guard b (F.R.symm j)},by simp,fun _ => by simp⟩
    · exact ⟨{Venue.guard b j},by simp,fun _ => by simp⟩
    · exact ⟨univ.image (pin b (F.P.atRow j c)),card_image_le.trans (by simp),
        fun t => by rw [ray_slot]; exact mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨U,hu,h⟩ := ha
  refine ⟨T ∪ U,(card_union_le _ _).trans (by omega),?_⟩
  intro t y hy
  rcases (F.net_row t _ _ _ _).mp hy with ⟨z,hz,rfl⟩|rfl
  · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hz⟩))
  · exact mem_union_right _ (h t)

variable {F}
include hs in
lemma four_node (b : Bool) (i : E) (x : Fin 8) :
    ∃ U : Finset (Venue J E), U.card ≤ 4 ∧
      ∀ z y, (F.net (σ z)).Adj (node b i x) y → y ∈ U := by
  classical
  let T := (univ.filter fun y => Town.adjacent x y).image (node (J := J) b i)
  have ht : T.card ≤ if terminal x then 2 else 3 := card_image_le.trans (card_KS x)
  let a := (i,Town.sideOf x)
  let d := mate F.P.O b a
  let U : Finset (Venue J E) := {pin d.1 d.2 (mode x),F.contact b a}
  have hu : U.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  refine ⟨T ∪ (if terminal x then U else ∅), (card_union_le _ _).trans ?_,?_⟩
  · split <;> simp_all only [ite_true,ite_false,Bool.false_eq_true,card_empty] <;> omega
  intro z y hy
  rcases (F.net_node _ _ _ _ _).mp hy with ⟨r,hr,rfl⟩|⟨hf,rfl⟩
  · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hr⟩))
  · rw [ite_eq_left hf,choices (hs z)]
    apply mem_union_right
    split <;> simp [U,a,d]

include hs in
lemma four_any (u : Venue J E) :
    ∃ U : Finset (Venue J E), U.card ≤ 4 ∧
      ∀ z y, (F.net (σ z)).Adj u y → y ∈ U := by
  classical
  obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
  · exact four_node hs b i x
  · obtain ⟨U,hu,h⟩ := F.four_row b j y
    exact ⟨U,hu,fun _ => h _⟩
  · refine ⟨{row b j 2,row b (F.R j) 1},(card_insert_le _ _).trans (by simp),?_⟩
    intro z y hy
    rw [mem_insert,mem_singleton]
    exact (F.net_guard _ b j y).mp hy

end Frame

end FixedHost.Rank.Graphic
