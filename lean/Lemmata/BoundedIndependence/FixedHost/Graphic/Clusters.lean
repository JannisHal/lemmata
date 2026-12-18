module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Links
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Partition a tour into clusters. Crossings between clusters are
kept separately from the edges internal to each cluster.
-/
structure Clusters (V W : Type) where
  cell : V → Finset W
  inhabited : ∀ i, (cell i).Nonempty
  unique : ∀ ⦃i j x⦄, x ∈ cell i → x ∈ cell j → i = j
  cover : ∀ x, ∃ i, x ∈ cell i

namespace Clusters
variable {V W : Type} (P : Clusters V W)

lemma apart (S : Finset V) : (S : Set V).PairwiseDisjoint P.cell :=
  fun _ _ _ _ hn => disjoint_left.mpr fun _ h h' => hn (P.unique h h')

variable [DecidableEq W]

def big (S : Finset V) := S.biUnion P.cell

lemma big_card (S : Finset V) : (P.big S).card = ∑ i ∈ S, (P.cell i).card :=
  card_biUnion (P.apart S)

lemma big_sum (S : Finset V) (f : W → ℕ) :
    (∑ x ∈ P.big S, f x) = ∑ i ∈ S, ∑ x ∈ P.cell i, f x :=
  sum_biUnion (P.apart S)

lemma big_in {S : Finset V} (hs : S.Nonempty) : (P.big S).Nonempty := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨x,hx⟩ := P.inhabited i
  exact ⟨x,mem_biUnion.mpr ⟨i,hi,hx⟩⟩

lemma big_out {S : Finset V} (hs : ∃ i, i ∉ S) : ∃ x, x ∉ P.big S := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨x,hx⟩ := P.inhabited i
  refine ⟨x,fun h => ?_⟩
  obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp h
  exact hi ((P.unique hx' hx) ▸ hj)

variable [Fintype W] (D : SubtourFree W)

def cross (i j : V) := ∑ x ∈ P.cell i, ∑ y ∈ P.cell j, D.w x y

omit [DecidableEq W] in
lemma cross_comm (i j : V) : P.cross D i j = P.cross D j i := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => D.symm _ _

omit [DecidableEq W] in
lemma cross_even (i : V) : ∃ k, P.cross D i i = 2*k :=
  D.double_edges (P.cell i)

omit [DecidableEq W] in
lemma internal_cap [Nontrivial V] (i : V) :
    P.cross D i i + 2 ≤ 2*(P.cell i).card := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨x,hx⟩ := P.inhabited j
  exact D.cut (P.cell i) (P.inhabited i) ⟨x,fun h => hj (P.unique hx h)⟩

lemma cross_sum (S : Finset V) (i : V) :
    (∑ j ∈ S, P.cross D i j) = ∑ x ∈ P.cell i, ∑ y ∈ P.big S, D.w x y := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (P.big_sum S (D.w x)).symm

lemma cross_total (S : Finset V) :
    (∑ i ∈ S, ∑ j ∈ S, P.cross D i j) =
    ∑ x ∈ P.big S, ∑ y ∈ P.big S, D.w x y := by
  rw [P.big_sum]
  exact sum_congr rfl fun i _ => P.cross_sum D S i

variable [Fintype V]

lemma big_all : P.big univ = univ := by
  ext x
  simp only [big,mem_biUnion,mem_univ,true_and,iff_true]
  exact P.cover _

lemma cross_cap (i : V) : (∑ j, P.cross D i j) ≤ 2*(P.cell i).card := by
  rw [P.cross_sum,P.big_all]
  have h := sum_le_sum (s := P.cell i) (fun x _ => D.cap x)
  simpa [mul_comm] using h

/-- A broken cluster misses an internal edge in addition to the one
    needed to leave its two ends free. -/
def broken : Finset V :=
  univ.filter fun i => P.cross D i i + 2 < 2*(P.cell i).card

omit [DecidableEq W] in
lemma broken_large (i : V) (hi : i ∈ P.broken D) : 1 < (P.cell i).card := by
  have hh := (mem_filter.mp hi).2
  omega

lemma budget [Nontrivial V] :
    (∑ i, P.cross D i i) + 2*Fintype.card V + 2*(P.broken D).card ≤
      2*Fintype.card W := by
  classical
  have aux (i : V) :
      P.cross D i i + 2 + 2*(if i ∈ P.broken D then 1 else 0) ≤
        2*(P.cell i).card := by
    have hc := P.internal_cap D i
    obtain ⟨k,hk⟩ := P.cross_even D i
    split
    · rename_i h
      have hh := (mem_filter.mp h).2
      omega
    · omega
  have hh := sum_le_sum (s := univ) (fun i _ => aux i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← P.big_card,P.big_all] at hh
  simpa [mul_comm] using hh

end Clusters

end FixedHost.Rank.Graphic
