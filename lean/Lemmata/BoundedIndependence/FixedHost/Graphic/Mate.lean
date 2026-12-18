module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Venue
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
Private ports form a matching independently of all signal bits.
Either two consecutive switches in one copy are paired, or a loose
end meets its counterpart.
-/
variable {E : Type}

def Loose (O : Order E) (a : Side E) : Prop := ∀ d, ¬O.wire a d

def mate (O : Order E) (b : Bool) (a : Side E) : Bool × Side E := by
  classical
  exact if h : ∃ d, O.wire a d then (b,h.choose) else (!b,a)

variable {O : Order E} {a d : Side E} {b : Bool}

lemma mate_wire (b : Bool) (h : O.wire a d) : mate O b a = (b,d) := by
  classical
  simp only [mate,dite_eq_left (show ∃ d, O.wire a d from ⟨_,h⟩)]
  exact Prod.ext rfl (O.unique_wire (Exists.choose_spec _) h)

lemma mate_loose (b : Bool) (h : Loose O a) : mate O b a = (!b,a) := by
  simp [mate,show ¬ ∃ d, O.wire a d from not_exists.mpr h]

lemma mate_cases (O : Order E) (b : Bool) (a : Side E) :
    (∃ d, O.wire a d ∧ mate O b a = (b,d)) ∨
    (Loose O a ∧ mate O b a = (!b,a)) := by
  by_cases h : ∃ d, O.wire a d
  · exact .inl ⟨_,h.choose_spec,mate_wire b h.choose_spec⟩
  · exact .inr ⟨not_exists.mp h,mate_loose b (not_exists.mp h)⟩

@[simp] lemma mate_twice (O : Order E) (b : Bool) (a : Side E) :
    mate O (mate O b a).1 (mate O b a).2 = (b,a) := by
  rcases mate_cases O b a with ⟨d,h,he⟩|⟨h,he⟩
  · rw [he]
    exact mate_wire b (O.symm h)
  · rw [he,mate_loose _ h]
    simp

lemma mate_diff (O : Order E) (b : Bool) (a : Side E) :
    (mate O b a).1 ≠ b ∨ (mate O b a).2.1 ≠ a.1 := by
  rcases mate_cases O b a with ⟨d,h,he⟩|⟨_,he⟩
  · exact .inr (by rw [he]; exact (O.wire_ne h).symm)
  · exact .inl (by rw [he]; simp)

lemma has_loose [Fintype E] [Nonempty E] (O : Order E) : ∃ a, Loose O a := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ O.depth univ_nonempty
  have he : O.prev i = i := by
    by_contra hn
    exact (O.earlier i hn).not_ge (hi _ (mem_univ _))
  refine ⟨(i,false),?_⟩
  intro a h
  rcases h with h|h
  · cases h.1
  · exact h.2.2.2 (h.2.2.1.symm.trans he)

end FixedHost.Rank.Graphic
