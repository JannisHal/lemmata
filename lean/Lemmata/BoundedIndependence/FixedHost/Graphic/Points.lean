module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Visited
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
Read the original group coordinate of each terminal, including
the ones that a switch uses internally. A guard receives the
intermediate coordinate of its two-letter step.
-/
variable {J E X H : Type} [DecidableEq E] [Group H] {g : ℕ}
    {A : Alphabet H g} {P : Plan J E X}

def point (L : P.Lift A) : Venue J E → H
  | (_, .inl (i,x)) => L.coord (P.row (i,Town.sideOf x))
  | (_, .inr (.inl (j,_))) => L.coord j
  | (_, .inr (.inr j)) => L.coord j * A.step west

@[simp] lemma point_pin (L : P.Lift A) (b : Bool) (a : Side E) (k : Bool) :
    point L (pin b a k) = L.coord (P.row a) := by simp [point,pin,node]

def letter (x : Fin 5) : Letter :=
  if x = 1 then east else if x = 2 then west else (color x,false)

lemma letter_inj : Function.Injective letter := by
  intro i j
  revert i j
  decide +kernel

@[simp] lemma letter_slot (c : Color) : letter (slot c) = (c,false) := by simp [letter]

structure Aligned (F : Frame J E X) (p : Equiv.Perm J) (S : Finset (Venue J E)) : Prop where
  good : ∀ ⦃b j⦄, guard b j ∈ S → F.R j = p j
  wired : ∀ ⦃b i x⦄, node b i x ∈ S → ∀ t, ∃ d, F.P.O.wire (i,t) d

namespace Visited
variable {J E X : Type} [DecidableEq E] {F : Frame J E X} {s : Side E → Bool}
    {w : Cube E} {S : Finset (Venue J E)} (h : Visited F s w S)
variable {H : Type} [Group H] [DecidableEq H] {g : ℕ} {A : Alphabet H g}
    (L : F.P.Lift A) {p : Equiv.Perm J} (hp : Ideal A L.coord p)
    (ha : Aligned F p S)

include h in
lemma through {b : Bool} {a : Side E} {k : Bool} (hx : pin b a k ∈ S) :
    L.coord (F.P.row a) * A.step (F.P.color a.1,false) ∈ S.image (point L) := by
  rw [← L.turn]
  exact mem_image.mpr ⟨_,h.other_side hx,by simp⟩

include h hp ha in
lemma outlet {b : Bool} {j : J} {x : Fin 5} (hx : F.ray s b j x ∈ S) :
    L.coord j * A.step (letter x) ∈ S.image (point L) := by
  rcases row_cases x with rfl|rfl|⟨c,rfl⟩
  · rw [Frame.ray_one] at hx
    have hj : F.R.symm j = p.symm j := by
      apply p.injective
      rw [← ha.good hx,F.R.apply_symm_apply,p.apply_symm_apply]
    change L.coord j * A.step east ∈ _
    rw [hp.back,← hj]
    exact mem_image.mpr ⟨_,hx,rfl⟩
  · rw [Frame.ray_two] at hx
    exact mem_image.mpr ⟨_,hx,rfl⟩
  · rw [Frame.ray_slot] at hx
    simpa only [letter_slot,Plan.row_at,Plan.color_at] using h.through L hx

include h hp ha in
lemma row_branch {b : Bool} {j : J} {x : Fin 5} (hx : row b j x ∈ S) :
    Branch A (S.image (point L)) (L.coord j) := by
  obtain ⟨u,v,hn,hu,hv⟩ := h.exits hx
  exact ⟨letter u,letter v,fun e => hn (letter_inj e),h.outlet L hp ha hu,h.outlet L hp ha hv⟩

include h hp ha in
lemma guard_branch {b : Bool} {j : J} (hx : guard b j ∈ S) :
    Branch A (S.image (point L)) (L.coord j * A.step west) := by
  obtain ⟨hi,hj⟩ := h.guard_row hx
  refine ⟨west,east,by decide,?_,?_⟩
  · rw [mul_assoc,A.twice,mul_one]
    exact mem_image.mpr ⟨_,hi,rfl⟩
  · rw [← hp j,← ha.good hx]
    exact mem_image.mpr ⟨_,hj,rfl⟩

include h hp ha in
lemma node_branch {b : Bool} {i : E} {x : Fin 8} (hx : node b i x ∈ S) (t : Bool) :
    Branch A (S.image (point L)) (L.coord (F.P.row (i,t))) := by
  have he := h.endpoint hx t
  by_cases hk : w i = s (i,t)
  · rw [hk,Frame.target_own] at he
    obtain ⟨d,hd⟩ := ha.wired hx t
    have hu : pin b d (s d) ∈ S := by simpa only [Frame.peer,mate_wire b hd] using he
    have hz : pin b (i,t) (w i) ∈ S := h.entire hx _
    refine ⟨(F.P.color i,false),(F.P.color i,true),by simp,h.through L hz,?_⟩
    rw [← L.wire hd]
    exact mem_image.mpr ⟨_,hu,by simp⟩
  · rw [Frame.target,ite_eq_right hk] at he
    exact h.row_branch L hp ha he

include h hp ha in
theorem large (hs : S.Nonempty) : g < S.card := by
  have hc : Spans A (S.image (point L)) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
    · exact h.node_branch L hp ha hu (Town.sideOf x)
    · exact h.row_branch L hp ha hu
    · exact h.guard_branch L hp ha hu
  exact (hc.large (hs.image _)).trans_le card_image_le

end Visited

end FixedHost.Rank.Graphic
