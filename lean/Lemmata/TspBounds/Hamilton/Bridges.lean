module

public import Lemmata.TspBounds.Common.Robust
public import Lemmata.TspBounds.Hamilton.Distinct
public import Lemmata.TspBounds.Hamilton.Splicing

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! All inputs are bridgeless. Across a cut with at most one crossing,
contacts 3 and 5 have the same colour, by two edge-disjoint paths.
Thus it is enough to check any input possessing a selected cycle. -/
noncomputable section
namespace Hamilton.Network
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)
variable {I V : Type} {P : Network I V} {b : Cube I} {σ : Equiv.Perm I}
variable {s : Tie I → Strip} {f : City s → Prop} {e : Route s}

lemma equal_contacts (h : (P.road b σ s).Except e f) (i : I) :
    f (.inl (i,3)) ↔ f (.inl (i,5)) := by
  by_cases ha : e = .inl (.inl (i,2)) ∨ e = .inl (.inl (i,3))
  · have ht : (P.road b σ s).Stable (Bundle.put s 0) f := by
      rintro (a|a) hp
      · exact (Nat.lt_irrefl _ hp).elim
      · exact h _ (by rcases ha with rfl|rfl <;> simp)
    have hh := (Bundle.reduce _ _ _ ht).2.1
    have h₃ : f (.inl (i,3)) ↔ f (.inl (i,8)) := hh (i,3) Nat.zero_lt_one
    have h₅ : f (.inl (i,5)) ↔ f (.inl (i,10)) := hh (i,4) Nat.zero_lt_one
    have h₆ : f (.inl (i,8)) ↔ f (.inl (i,9)) :=
      h (.inl (.inl (i,6))) (by rcases ha with rfl|rfl <;> simp)
    have h₇ : f (.inl (i,9)) ↔ f (.inl (i,10)) :=
      h (.inl (.inl (i,7))) (by rcases ha with rfl|rfl <;> simp)
    exact h₃.trans (h₆.trans (h₇.trans h₅.symm))
  · have h₂ : f (.inl (i,3)) ↔ f (.inl (i,4)) :=
      h (.inl (.inl (i,2))) (fun eq => ha (.inl eq.symm))
    exact h₂.trans (h (.inl (.inl (i,3))) (fun eq => ha (.inr eq.symm)))

lemma invariant (h : (P.road b σ s).Except e f) (c : Cube I) (p : Port I) (o : Bool) :
    f (.inl (P.contact c p o)) ↔ f (.inl (P.contact b p o)) := by
  obtain ⟨i,j⟩ := p
  fin_cases j
  · rfl
  · change f (.inl (i,if (P.a i ^^ c i ^^ o) then 5 else 3)) ↔
      f (.inl (i,if (P.a i ^^ b i ^^ o) then 5 else 3))
    split <;> split <;> first | rfl | exact equal_contacts h i | exact (equal_contacts h i).symm
  · rfl

lemma transfer (h : (P.road b σ s).Except e f) (c : Cube I) :
    (P.road c σ s).Except e f := by
  rintro ((a|p)|a) hn
  · exact h _ hn
  · exact (invariant h c p false).trans
      ((h _ hn).trans (invariant h c (P.next.symm p) true).symm)
  · exact h _ hn

variable [DecidableEq V] [DecidableEq I] [Fintype I] {u : Cube V} {J : Finset I}

omit [DecidableEq I] [Fintype I] in
lemma factor_le (P : Network I V) (u : Cube V) (s : Tie I → Strip) (e : Route s) :
    P.factor u s e ≤ 1 := by
  rcases e with (a|p)|(a|⟨a,j|j⟩)
  · exact Bool.toNat_le _
  · exact Bool.toNat_le _
  · exact le_rfl
  · exact le_rfl
  · exact Nat.zero_le _

lemma resilient (h : (P.before u s).Marks (P.factor u s) (tip s) J) (b : Cube I) :
    (P.road b (spliceAt J) s).Resilient := by
  have hr := (linked h).resilient (fun x => by rw [P.two]; decide) (P.factor_le u s)
  exact fun e f hf => hr e f (transfer hf _)

end Hamilton.Network
