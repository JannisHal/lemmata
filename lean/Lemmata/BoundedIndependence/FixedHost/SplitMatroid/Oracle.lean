module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Interpolation
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Independence with two systems of linear equations. The first solver
may return any solution with nonzero denominator and the second any
codeword solving the division equation. An empty answer is permitted
precisely when the respective system has no admissible solution.
-/
variable {m h r : ℕ} {E F : Type} [DecidableEq E] [_root_.Field F]

def Answer {X : Type} (P : X → Prop) : Option X → Prop
  | none => ∀ x, ¬ P x
  | some x => P x

namespace Spaces
variable (L : Spaces F m r) (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F) (W : Finset E)

def First (z : Vec F m × Vec F m) := L.Solution e σ W z.1 z.2
def Second (z : Vec F m × Vec F m) (f : Vec F m) := f ∈ L.code ∧ z.1 = f*z.2

def pass (first : Option (Vec F m × Vec F m)) (second : Option (Vec F m)) : Prop :=
  W.card ≤ m ∧ match first,second with
    | some _, some f => (W ∩ transversal e σ f).card ≤ r
    | _,_ => True

def uncapped : Prop := W.card ≤ m ∧ ∀ f ∈ L.code, (W ∩ transversal e σ f).card ≤ r

lemma uncapped_iff : L.uncapped e σ W ↔ W.card ≤ m ∧ ¬∃ f, L.Violation e σ W f := by
  simp [uncapped,Violation]

variable [Fintype F]

theorem test {first : Option (Vec F m × Vec F m)} {second : Option (Vec F m)}
    (h1 : Answer (L.First e σ W) first)
    (h2 : ∀ z, first = some z → Answer (L.Second z) second) :
    pass (r := r) e σ W first second ↔ L.uncapped e σ W := by
  rw [uncapped_iff]
  apply and_congr_right
  intro hW
  cases first with
  | none =>
    have hn : ¬∃ f, L.Violation e σ W f := by
      rintro ⟨f,hf⟩
      obtain ⟨q,d,h⟩ := solve hW hf
      exact h1 (q,d) h
    exact iff_of_true trivial hn
  | some z =>
    have hs : L.Solution e σ W z.1 z.2 := h1
    have hh := h2 z rfl
    cases second with
    | none =>
      have hn : ¬∃ f, L.Violation e σ W f := by
        rintro ⟨f,hf⟩
        exact hh f ⟨hf.1,identity hf hs⟩
      exact iff_of_true trivial hn
    | some f =>
      have he : f ∈ L.code ∧ z.1 = f*z.2 := hh
      rw [arbitrary_solution hs he.1 he.2,not_lt]

end Spaces

end FixedHost.Rank.SplitMatroid
