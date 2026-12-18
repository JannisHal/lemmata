module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Exterior
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! Deficit parity and the clean switch with all four ports allowed
two exterior neighbors. Only the zero-deficit case needs the cut bounds. -/
namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] [Fintype E] {p : ℕ}
  (P : Plan J E X) (s : Side E → Bool) (C : Circuit (Town E p))

def deficit (i : E) := ∑ x, (P.graph s C).loss (node p i x)

lemma exact_degree (i : E) (x : Fin 8) (A : Finset (Fin 8))
    (h : ∀ y, adjacent x y = true ↔ y ∈ A) :
    (P.graph s C).loss (node p i x) + ((P.extGraph s C).deg (node p i x) +
      ∑ y ∈ A, (P.graph s C).w (node p i x) (node p i y)) = 2 := by
  have hh := (P.graph s C).loss_add (node p i x)
  rw [P.total_deg s C i x] at hh
  refine Eq.trans ?_ hh
  congr 2
  exact sum_subset (subset_univ _) fun y _ hy =>
    P.internal_zero s C i x y (Bool.eq_false_iff.mpr (mt (h y).mp hy))

lemma parity_deg (i : E) :
    (P.deficit s C i +
      ((P.extGraph s C).deg (node p i 0) + (P.extGraph s C).deg (node p i 2) +
      (P.extGraph s C).deg (node p i 5) + (P.extGraph s C).deg (node p i 7))) % 2 = 0 := by
  have he (x : Fin 8) : (P.graph s C).loss (node p i x) +
      ((P.extGraph s C).deg (node p i x) +
        (P.graph s C).count (node p i x) (block p i)) = 2 := by
    have hh := (P.graph s C).loss_add (node p i x)
    rw [P.total_deg s C i x] at hh
    simpa [SubtourFree.count,block,sum_map] using hh
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  obtain ⟨k,hk⟩ := (P.graph s C).double_edges (block p i)
  have he' : (∑ x, (P.graph s C).count (node p i x) (block p i)) = 2*k := by
    simpa only [block,sum_map,embed_apply] using hk
  rw [he'] at hh
  have hh' : (∑ x, (P.extGraph s C).deg (node p i x)) =
      (P.extGraph s C).deg (node p i 0) + (P.extGraph s C).deg (node p i 2) +
      (P.extGraph s C).deg (node p i 5) + (P.extGraph s C).deg (node p i 7) := by
    have hu : (univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
    rw [hu]
    simp [sum_insert,P.exterior_zero s C i 1 (by decide),P.exterior_zero s C i 3 (by decide),
      P.exterior_zero s C i 4 (by decide),P.exterior_zero s C i 6 (by decide),add_assoc]
  rw [hh'] at hh
  unfold deficit
  omega

omit [DecidableEq E] [Fintype E] in
def sampleTile (i : E) (hp : 0 < p) : Tile (Town E p) where
  pt := embed p i
  before := .inr ⟨0,hp⟩
  after := .inr ⟨0,hp⟩
  cs := ∅
  ds := ∅
  outside _ := by simp [node]
  afterOut _ := by simp [node]
  cs1 := by simp
  cs3 := by simp
  ds4 := by simp
  ds6 := by simp

lemma clean (i : E) (hp : 0 < p) (h : P.deficit s C i = 0) :
    let M := fun x => (P.extGraph s C).deg (node p i x)
    (M 0 = 1 ∧ M 2 = 0 ∧ M 5 = 0 ∧ M 7 = 1) ∨
    (M 0 = 0 ∧ M 2 = 1 ∧ M 5 = 1 ∧ M 7 = 0) := by
  dsimp only
  have h0 (x) : (P.graph s C).loss (node p i x) = 0 := by
    have he := single_le_sum (f := fun z => (P.graph s C).loss (node p i z))
      (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ x)
    exact Nat.eq_zero_of_le_zero (he.trans h.le)
  have d0 := P.exact_degree s C i 0 {1,4} (by decide)
  have d1 := P.exact_degree s C i 1 {0,2} (by decide)
  have d2 := P.exact_degree s C i 2 {1,3} (by decide)
  have d3 := P.exact_degree s C i 3 {2,4,7} (by decide)
  have d4 := P.exact_degree s C i 4 {0,3,5} (by decide)
  have d5 := P.exact_degree s C i 5 {4,6} (by decide)
  have d6 := P.exact_degree s C i 6 {5,7} (by decide)
  have d7 := P.exact_degree s C i 7 {3,6} (by decide)
  simp [sum_insert,h0,P.exterior_zero s C i 1 (by decide),P.exterior_zero s C i 3 (by decide),
    P.exterior_zero s C i 4 (by decide),P.exterior_zero s C i 6 (by decide)]
    at d0 d1 d2 d3 d4 d5 d6 d7
  have hl := Wired.cycleLeft (P.graph s C) (sampleTile i hp)
  have hr := Wired.cycleRight (P.graph s C) (sampleTile i hp)
  have hu := Wired.cycleRing (P.graph s C) (sampleTile i hp)
  simp only [sampleTile,embed_apply] at hl hr hu
  have y01 := (P.graph s C).symm (node p i 0) (node p i 1)
  have y04 := (P.graph s C).symm (node p i 0) (node p i 4)
  have y12 := (P.graph s C).symm (node p i 1) (node p i 2)
  have y23 := (P.graph s C).symm (node p i 2) (node p i 3)
  have y34 := (P.graph s C).symm (node p i 3) (node p i 4)
  have y37 := (P.graph s C).symm (node p i 3) (node p i 7)
  have y45 := (P.graph s C).symm (node p i 4) (node p i 5)
  have y56 := (P.graph s C).symm (node p i 5) (node p i 6)
  have y67 := (P.graph s C).symm (node p i 6) (node p i 7)
  have b01 := (P.graph s C).binary (node p i 0) (node p i 1)
  have b04 := (P.graph s C).binary (node p i 0) (node p i 4)
  have b12 := (P.graph s C).binary (node p i 1) (node p i 2)
  have b23 := (P.graph s C).binary (node p i 2) (node p i 3)
  have b34 := (P.graph s C).binary (node p i 3) (node p i 4)
  have b37 := (P.graph s C).binary (node p i 3) (node p i 7)
  have b45 := (P.graph s C).binary (node p i 4) (node p i 5)
  have b56 := (P.graph s C).binary (node p i 5) (node p i 6)
  have b67 := (P.graph s C).binary (node p i 6) (node p i 7)
  by_cases hx : (P.graph s C).w (node p i 2) (node p i 3) = 1
  · left; omega
  · right; omega

end Plan

end FixedHost.Rank.Paired
