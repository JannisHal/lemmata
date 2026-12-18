module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Move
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
Inside a block, a vertex may also have a designated outer
neighbor. Use the same decomposition to count degrees and to
read any solution supported on the graph.
-/
structure Star {V I : Type} (G : SimpleGraph V) (x : V)
    (f : I → V) (L : I → Bool) (a : Bool) (z : V) : Prop where
  inj : Function.Injective f
  apart : ∀ i, z ≠ f i
  adj : ∀ y, G.Adj x y ↔ (∃ i, L i ∧ y = f i) ∨ (a ∧ y = z)

namespace Star
variable {V I : Type} [Fintype I] {G : SimpleGraph V} {x : V} {f : I → V}
    {L : I → Bool} {a : Bool} {z : V} (h : Star G x f L a z)
include h

lemma degree : DegreeAt G x ((univ.filter fun i => L i).card + a.toNat) := by
  classical
  let U := (univ.filter fun i => L i).image f
  have hn : z ∉ U := by
    intro hz
    obtain ⟨i,_,he⟩ := mem_image.mp hz
    exact h.apart i he.symm
  have hu : U.card = (univ.filter fun i => L i).card := card_image_of_injective _ h.inj
  have hm (y : V) : y ∈ U ↔ ∃ i, L i ∧ y = f i := by
    simp only [U,mem_image,mem_filter,mem_univ,true_and]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  cases a
  · exact ⟨U,hu,fun y => by simp [h.adj,hm]⟩
  · exact ⟨insert z U,by simp [hn,hu],fun y => by simp [h.adj,hm,or_comm]⟩

variable [Fintype V] {D : SubtourFree V}

lemma degree_sum (hs : Supported G D) :
    D.deg x = (if a then D.w x z else 0) +
      ∑ i ∈ univ.filter (fun i => L i), D.w x (f i) := by
  classical
  let U := (univ.filter fun i => L i).image f
  have hn : z ∉ U := by
    intro hz
    obtain ⟨i,_,he⟩ := mem_image.mp hz
    exact h.apart i he.symm
  have he : D.deg x = D.count x (insert z U) := by
    symm
    apply D.count_eq_deg
    intro y hy
    rcases (h.adj _).mp (hs hy) with ⟨i,hi,rfl⟩|⟨_,rfl⟩
    · exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
    · exact mem_insert_self _ _
  rw [he,SubtourFree.count,sum_insert hn,sum_image h.inj.injOn]
  split
  · rfl
  · rename_i ha
    have hz : D.w x z = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hw
      rcases (h.adj _).mp (hs hw) with ⟨i,_,he⟩|⟨hh,_⟩
      · exact h.apart i he
      · exact ha hh
    rw [hz]

lemma all_sum (hs : Supported G D) :
    D.deg x = (if a then D.w x z else 0) + ∑ i, D.w x (f i) := by
  rw [h.degree_sum hs]
  congr 1
  refine sum_subset (subset_univ _) ?_
  intro i hi hn
  apply Nat.eq_zero_of_not_pos
  intro hw
  rcases (h.adj _).mp (hs hw) with ⟨j,hj,he⟩|⟨_,he⟩
  · obtain rfl := h.inj he
    exact hn (mem_filter.mpr ⟨hi,hj⟩)
  · exact h.apart i he.symm

end Star
namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)

variable {F s K}

lemma Consistent.node_star (h : F.Consistent s K) (b : Bool) (i : E) (x : Fin 8) :
    Star (graph h) (node b i x) (node b i) (K.inner i x) (terminal x && K.use i (mode x))
      (F.target s b (i,Town.sideOf x) (mode x)) where
  inj _ _ he := ((node_eq _ _ _ _ _ _).mp he).2.2
  apart := F.off_node s b (i,Town.sideOf x) (mode x)
  adj y := by rw [Bool.and_eq_true,and_assoc]; exact F.move_node s K b i x y

lemma Consistent.row_star (h : F.Consistent s K) (b : Bool) (j : J) (x : Fin 5) :
    Star (graph h) (row b j x) (row b j) (K.ring j x) (F.exitAt s K j x)
      (F.ray s b j x) where
  inj _ _ he := ((row_eq _ _ _ _ _ _).mp he).2.2
  apart := F.off_row s b j x
  adj := F.move_row s K b j x

lemma Consistent.guard_two (h : F.Consistent s K) (b : Bool) (j : J) :
    DegreeAt (graph h) (guard b j) 2 := by
  classical
  refine ⟨{row b j 2,row b (F.R j) 1},card_pair (by simp),?_⟩
  intro y
  rw [mem_insert,mem_singleton]
  exact F.move_guard s K b j y

end Frame

end FixedHost.Rank.Graphic
