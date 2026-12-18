module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Merge
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Read the permutation with a single orbit as a symmetric circuit
satisfying the subtour inequalities. The hypothesis on the number of
cities rules out loops and doubled edges.
-/
variable {V : Type} [DecidableEq V] [Fintype V] {p : Equiv.Perm V}
    {u v : V} {S : Finset V}

namespace Single
variable (h : Single p) (hV : 3 ≤ Fintype.card V)
include h hV

omit [DecidableEq V] in
lemma moves (x : V) : p x ≠ x := by
  intro he
  have hh : Stable p {x} := stable_of_maps (by simpa)
  have hc := congrArg Finset.card (h _ (singleton_nonempty x) hh)
  rw [card_singleton,card_univ] at hc
  omega

lemma no_pair (x : V) : p (p x) ≠ x := by
  intro he
  have hh : Stable p {x,p x} := by
    apply stable_of_maps
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp [he]
  have hc := congrArg Finset.card (h _ (insert_nonempty _ _) hh)
  have ht := card_insert_le x ({p x} : Finset V)
  rw [card_singleton] at ht
  rw [card_univ] at hc
  omega

end Single

def arc (p : Equiv.Perm V) (x y : V) : ℕ := if p x = y then 1 else 0
def steps (p : Equiv.Perm V) (x y : V) := arc p x y + arc p y x

lemma through (p : Equiv.Perm V) (x : V) :
    (∑ y, steps p x y) = 2 := by
  have he (y : V) : p y = x ↔ y = p.symm x := p.eq_symm_apply.symm
  simp [steps,arc,sum_add_distrib,he]

omit [Fintype V] in
lemma inward (p : Equiv.Perm V) (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ S, steps p x y) = 2*(S.filter (fun x => p x ∈ S)).card := by
  simp only [steps,sum_add_distrib]
  rw [sum_comm (f := fun x y => arc p y x),two_mul]
  simp [arc]

lemma exits (h : Single p) (hs : S.Nonempty) (ho : ∃ v, v ∉ S) :
    (S.filter (fun x => p x ∈ S)).card < S.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h' => ?_⟩
  have he := h S hs (stable_of_maps fun x hx => (mem_filter.mp (h' hx)).2)
  obtain ⟨v,hv⟩ := ho
  exact hv (by simp [he])

def circuit (h : Single p) (hV : 3 ≤ Fintype.card V) : Circuit V where
  w := steps p
  symm _ _ := Nat.add_comm _ _
  zero x := by simp [steps,arc,h.moves hV x]
  binary a b := by
    have hh := h.no_pair hV a
    unfold steps arc
    split_ifs with h1 h2
    · exact (hh (by rw [h1,h2])).elim
    all_goals decide
  cap a := (through p a).le
  cut S hs ho := by
    rw [inward]
    have := exits h hs ho
    omega
  full := through p

end FixedHost.Rank.Graphic
