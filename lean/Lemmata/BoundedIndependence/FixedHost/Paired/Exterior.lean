module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Yes
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Separate the retained exterior edges from the internal switch edges.
Exterior counts are exact natural numbers, even at ports with two
possible neighbors.
-/

namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] [Fintype E] {p : ℕ}
  (P : Plan J E X) (s : Side E → Bool) (C : Circuit (Town E p))

def outside (p : ℕ) : Pricing (Town E p) := by
  classical
  exact {
    cheap x y := decide (P.external s x y)
    symm x y := decide_eq_decide.mpr ⟨P.swap,P.swap⟩
  }

abbrev extGraph := C.retain (P.outside s p)
abbrev graph := C.retain (P.price p s)

lemma live {x y : Town E p} (h : 0 < (P.extGraph s C).w x y) :
    P.external s x y := by
  classical
  by_contra hn
  simp [extGraph,Circuit.retain,outside,hn] at h

lemma partition (i : E) (x : Fin 8) (y : Town E p) :
    (P.graph s C).w (node p i x) y = (P.extGraph s C).w (node p i x) y +
      (if y ∈ block p i then (P.graph s C).w (node p i x) y else 0) := by
  by_cases hy : y ∈ block p i
  · obtain ⟨z,rfl⟩ := mem_block.mp hy
    have hh : (P.extGraph s C).w (node p i x) (node p i z) = 0 := by
      by_contra! h
      exact P.distinct (P.live s C (Nat.pos_of_ne_zero h)) rfl
    simp [hh]
  · have hh : ¬internal (node p i x) y := by
      cases y with
      | inl t =>
        obtain ⟨j,k⟩ := t
        change ¬internal _ (node p j k)
        intro h
        have := (internal_node _ _ _ _).mp h
        exact hy ((node_mem _ _ _ _).mpr this.1.symm)
      | inr _ => exact id
    classical
    rw [ite_eq_right hy,add_zero]
    simp [graph,extGraph,Circuit.retain,price,outside,hh]

lemma total_deg (i : E) (x : Fin 8) :
    (P.graph s C).deg (node p i x) =
      (P.extGraph s C).deg (node p i x) +
        ∑ y : Fin 8, (P.graph s C).w (node p i x) (node p i y) := by
  have he := sum_congr (s₁ := univ) rfl (fun y _ => P.partition s C i x y)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,block,sum_map] at he
  exact he

lemma internal_zero (i : E) (x y : Fin 8) (h : adjacent x y = false) :
    (P.graph s C).w (node p i x) (node p i y) = 0 := by
  have hh : ¬(P.price p s).cheap (node p i x) (node p i y) := by
    rw [P.same_block,h]; decide
  simp only [graph,Circuit.retain,ite_eq_right hh]

lemma exterior_zero (i : E) (x : Fin 8) (h : x ≠ 0 ∧ x ≠ 2 ∧ x ≠ 5 ∧ x ≠ 7) :
    (P.extGraph s C).deg (node p i x) = 0 := by
  apply sum_eq_zero
  intro y _
  by_contra! hn
  have hx (a : Side E) (u : Bool) : node p i x ≠ pin p a u := by
    intro he
    rw [pin,node_eq] at he
    have hh := he.2
    cases ha : a.2 <;> cases u <;> simp [ha,index] at hh <;> simp_all
  obtain ⟨a,c,he⟩ := P.live s C (Nat.pos_of_ne_zero hn)
  exact he.elim (fun h => hx a _ h.1) (fun h => hx a _ h.1)

end Plan

end FixedHost.Rank.Paired
