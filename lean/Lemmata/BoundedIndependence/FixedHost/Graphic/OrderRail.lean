module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Span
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
Change a permutation with long cycles to one cyclic order.
Each swap of successors consumes at most two changed positions.
Each old cycle starts with a reserve of two such positions.
-/
variable {J : Type} [DecidableEq J] {p r : Equiv.Perm J} {g : ℕ}

def changed (p r : Equiv.Perm J) (i : J) : ℕ := if r i = p i then 0 else 1

def Reserve (g : ℕ) (p r : Equiv.Perm J) : Prop :=
  ∀ S : Finset J, S.Nonempty → Stable r S →
    g*(2+∑ i ∈ S, changed p r i) ≤ 4*S.card

lemma change_two {S : Finset J} {u v : J} (hu : u ∈ S) (hv : v ∈ S) :
    (∑ i ∈ S, changed p (merge r u v) i) ≤ (∑ i ∈ S, changed p r i) + 2 := by
  calc
    _ ≤ ∑ i ∈ S, (changed p r i + (if i = u then 1 else 0) +
          (if i = v then 1 else 0)) := by
      refine sum_le_sum fun i _ => ?_
      have he : changed p (merge r u v) i ≤ 1 := by unfold changed; split <;> decide
      by_cases hi : i = u
      · rw [ite_eq_left hi]; omega
      by_cases hj : i = v
      · rw [ite_eq_left hj]; omega
      simp [changed,merge_else hi hj,hi,hj]
    _ = _ := by simp [sum_add_distrib,hu,hv,add_assoc]

lemma Reserve.swap {T : Finset J} {u v : J} (h : Reserve g p r) (ht : Stable r T)
    (hu : u ∈ T) (hv : v ∉ T) : Reserve g p (merge r u v) := by
  intro S hs hr
  obtain ⟨hr',he⟩ := merge_stable ht hu hv hr
  by_cases hm : u ∈ S
  · have hm' := he.mp hm
    have ha := h _ ⟨u,mem_inter.mpr ⟨hm,hu⟩⟩ (hr'.inter ht)
    have hb := h _ ⟨v,mem_sdiff.mpr ⟨hm',hv⟩⟩ (hr'.diff ht)
    have hh := Nat.add_le_add ha hb
    rw [← Nat.mul_add,← Nat.mul_add,card_inter_add_card_sdiff] at hh
    refine le_trans (Nat.mul_le_mul_left g ?_) hh
    have hd := change_two (p := p) (r := r) hm hm'
    have hc := sum_inter_add_sum_sdiff S T (changed p r)
    omega
  · have hh : (∑ i ∈ S, changed p (merge r u v) i) = ∑ i ∈ S, changed p r i :=
      sum_congr rfl fun i hi => by
        simp only [changed,merge_else (ne_of_mem_of_not_mem hi hm)
          (ne_of_mem_of_not_mem hi (mt he.mpr hm))]
    rw [hh]
    exact h S hs hr'

variable [Fintype J] [Nonempty J]

theorem join_rail (h : ∀ S : Finset J, S.Nonempty → Stable p S → g ≤ 2*S.card) :
    ∃ r : Equiv.Perm J, Single r ∧ g*(∑ i, changed p r i) ≤ 4*Fintype.card J := by
  classical
  have hp : Reserve g p p := by
    intro S hs ht
    have := h S hs ht
    simp only [changed,ite_true,sum_const_zero,add_zero]
    omega
  let T := univ.filter (Reserve g p)
  obtain ⟨r,hr,hmin⟩ := exists_min_image T (fun r => (sets r).card)
    ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have hh := (mem_filter.mp hr).2
  refine ⟨r,?_,?_⟩
  · intro S hs ht
    obtain ⟨u,hu⟩ := hs
    apply eq_univ_of_forall
    intro v
    by_contra hv
    have hx : merge r u v ∈ T := mem_filter.mpr ⟨mem_univ _,hh.swap ht hu hv⟩
    exact (decrease ht hu hv).not_ge (hmin _ hx)
  · have hu := hh univ univ_nonempty (by intro i; simp)
    rw [card_univ] at hu
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hu

end FixedHost.Rank.Graphic
