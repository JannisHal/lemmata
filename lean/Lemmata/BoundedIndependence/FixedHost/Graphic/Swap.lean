module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Transfer
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Swap the outgoing arcs of two vertices on different cycles.
A closed set after the swap was closed before it and contains either
both vertices or neither. No enumeration of the cycles is necessary.
-/
variable {V : Type} {p : Equiv.Perm V} {S T : Finset V} {u v : V}

def Stable (p : Equiv.Perm V) (S : Finset V) := ∀ x, p x ∈ S ↔ x ∈ S

lemma Stable.symm (h : Stable p S) : Stable p.symm S := by
  intro x
  simpa only [Equiv.apply_symm_apply] using (h (p.symm x)).symm

lemma stable_of_maps (h : ∀ x ∈ S, p x ∈ S) : Stable p S := by
  classical
  have he : S.image p = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr h) (card_image_of_injective S p.injective).ge
  intro x
  refine ⟨fun hx => ?_,h x⟩
  rw [← he] at hx
  obtain ⟨y,hy,hy'⟩ := mem_image.mp hx
  exact p.injective hy' ▸ hy

lemma Stable.reindex (h : Stable p S) (f : V → ℕ) :
    ∑ x ∈ S, f (p x) = ∑ x ∈ S, f x := by
  exact sum_bij' (fun x _ => p x) (fun x _ => p.symm x)
    (fun x hx => (h x).mpr hx) (fun x hx => (h.symm x).mpr hx)
    (fun x _ => p.symm_apply_apply x) (fun x _ => p.apply_symm_apply x)
    (fun _ _ => rfl)

variable [DecidableEq V]

lemma Stable.inter (h : Stable p S) (ht : Stable p T) : Stable p (S ∩ T) :=
  fun x => by simp [h x,ht x]

lemma Stable.diff (h : Stable p S) (ht : Stable p T) : Stable p (S \ T) :=
  fun x => by simp [h x,ht x]

def merge (p : Equiv.Perm V) (u v : V) := (Equiv.swap u v).trans p

@[simp] lemma merge_left : merge p u v u = p v := by simp [merge]
@[simp] lemma merge_right : merge p u v v = p u := by simp [merge]
lemma merge_else {x : V} (hu : x ≠ u) (hv : x ≠ v) : merge p u v x = p x :=
  congrArg p (Equiv.swap_apply_of_ne_of_ne hu hv)

lemma merge_stable (ht : Stable p T) (hu : u ∈ T) (hv : v ∉ T)
    (hs : Stable (merge p u v) S) : Stable p S ∧ (u ∈ S ↔ v ∈ S) := by
  let f := fun x => if x ∈ S then 1 else 0
  have he (x : V) : f (merge p u v x) = f x := by simp [f,hs x]
  have hu' : f (p u) = f u := by
    have hh := ht.reindex f
    rw [← sum_erase_add _ _ hu,← sum_erase_add T f hu] at hh
    have hh' : (∑ x ∈ T.erase u, f (p x)) = ∑ x ∈ T.erase u, f x := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hn,hm⟩ := mem_erase.mp hx
      rw [← merge_else hn (ne_of_mem_of_not_mem hm hv),he]
    rw [hh'] at hh
    exact Nat.add_left_cancel hh
  have hpu : p u ∈ S ↔ u ∈ S := by
    by_cases h : u ∈ S <;> simpa [f,h] using hu'
  have hv' : p u ∈ S ↔ v ∈ S := by simpa using hs v
  have heq := hpu.symm.trans hv'
  refine ⟨?_,heq⟩
  intro x
  by_cases hx : x = u
  · exact hx.symm ▸ hpu
  by_cases hy : x = v
  · subst x
    exact (by simpa using hs u : p v ∈ S ↔ u ∈ S).trans heq
  · rw [← merge_else hx hy]
    exact hs x

end FixedHost.Rank.Graphic
