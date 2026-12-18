module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Decoder
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Sparse metrics. The internal graph has at most three neighbors per
city and at most two at the four ports. A port participates in a
triangle or a single wire. Padding cities have no cheap edges.
-/
def Bounded {Y : Type} [Fintype Y] (q : ℕ) (D : Pricing Y) : Prop :=
  ∀ x, (univ.filter (fun y => D.cheap x y)).card ≤ q

lemma Bounded.pull {Y Z : Type} [Fintype Y] [Fintype Z] {q : ℕ}
    {D : Pricing Y} (h : Bounded q D) (e : Z ≃ Y) : Bounded q (D.pull e) := by
  intro x
  apply le_trans _ (h (e x))
  rw [← card_map (f := e.toEmbedding)]
  apply card_le_card
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩

namespace Town
variable {E : Type} {p : ℕ}

def inside : Town E p → Finset (Town E p)
  | .inl (i,x) => (univ.filter (fun y => adjacent x y)).map (embed p i)
  | .inr _ => ∅

lemma internal_mem {x y : Town E p} (h : internal x y) : y ∈ inside x := by
  obtain ⟨i,u⟩|k := x <;> obtain ⟨j,v⟩|l := y <;> simp only [internal] at h
  · obtain ⟨rfl,h⟩ := h
    exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma base_three : ∀ i, (univ.filter (fun j => adjacent i j)).card ≤ 3 := by decide +kernel

lemma base_two : ∀ a b, (univ.filter (fun j => adjacent (index a b) j)).card ≤ 2 := by
  decide +kernel

lemma inside_le (x : Town E p) : (inside x).card ≤ 3 := by
  obtain ⟨i,u⟩|k := x
  · rw [inside,card_map]
    exact base_three _
  · simp [inside]

lemma inside_pin (a : Side E) (b : Bool) : (inside (pin p a b)).card ≤ 2 := by
  rw [pin,node,inside,card_map]
  exact base_two _ _

end Town

namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] (P : Plan J E X)
  {p : ℕ} (s : Side E → Bool)

lemma triangle_small (p : ℕ) (a : Side E) :
    ∃ T : Finset (Town E p), T.card ≤ 2 ∧
      ∀ y, P.external s (rowPort p s a) y → y ∈ T := by
  let S := (univ : Finset Color).erase (P.color a.1)
  let f := fun c => rowPort p s (P.atRow (P.row a) c)
  refine ⟨S.image f,card_image_le.trans ?_,?_⟩
  · simp [S,Color]
  intro y h
  obtain ⟨d,rfl,hd⟩ := P.public_out h
  refine mem_image.mpr ⟨P.color d.1,mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
  · exact fun he => hd.2 (P.eq_of_row hd.1 he.symm)
  · simp [f,hd.1]

lemma wire_small {a c : Side E} (h : P.O.wire a c) :
    ∀ y, P.external s (privatePort p s a) y → y ∈ ({privatePort p s c} : Finset (Town E p)) := by
  intro y hy
  obtain ⟨d,rfl,hd⟩ := P.private_out hy
  simp [P.O.unique_wire hd h]

lemma near {x y : Town E p} (h : P.external s x y) :
    (inside x).card ≤ 2 ∧ ∃ T : Finset (Town E p), T.card ≤ 2 ∧
      ∀ z, P.external s x z → z ∈ T := by
  rcases h with ⟨a,c,⟨rfl,rfl,_⟩|⟨rfl,rfl,hw⟩⟩
  · exact ⟨inside_pin _ _, P.triangle_small s p a⟩
  · exact ⟨inside_pin _ _,{privatePort p s c},by simp,P.wire_small s hw⟩

theorem degree_four [Fintype E] (p : ℕ) : Bounded 4 (P.price p s) := by
  intro x
  by_cases h : ∃ y, P.external s x y
  · obtain ⟨hi,T,ht,he⟩ := P.near s h.choose_spec
    refine le_trans (card_le_card (t := inside x ∪ T) ?_)
      ((card_union_le _ _).trans (by omega))
    intro y hy
    exact mem_union.mpr (((P.cheap).mp (mem_filter.mp hy).2).imp internal_mem (he y))
  · refine le_trans (card_le_card (t := inside x) ?_) ((inside_le _).trans (by decide))
    intro y hy
    exact internal_mem (((P.cheap).mp (mem_filter.mp hy).2).resolve_right (fun he => h ⟨_,he⟩))

end Plan

end FixedHost.Rank.Paired
