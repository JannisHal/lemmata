module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Relay
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Read sets are fixed independently of the input. We even restrict the
achievable right-hand sides to assignments shared across the group
coordinates. This allows independence to be checked using only the
last coordinate of each shuffled label.
-/
namespace Layered
variable {H : Type} [Group H] {l n g : ℕ} (A : Alphabet H g) (ω : Draws H l n)

lemma carried (k : ℕ) (j : Row H l n) :
    ∃ U : Finset (Row H l n), U.card ≤ k ∧
      Local.Reads U (fun x => carry A ω x k j) := by
  classical
  induction k generalizing j with
  | zero => exact ⟨∅,by simp,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨U,hU,hu⟩ := ih (parent A ω j)
    refine ⟨insert (parent A ω j) U,(card_insert_le _ _).trans (by omega),?_⟩
    intro x y he
    have ht := hu x y (fun i hi => he _ (mem_insert_of_mem hi))
    dsimp only at ht ⊢
    rw [carry,carry,he _ (mem_insert_self _ _),ht]

lemma reads (a : Side (Tile H l n)) :
    ∃ U : Finset (Row H l n), U.card ≤ 2*l ∧ Local.Reads U (fun x => labels A ω x a) := by
  classical
  let j := site A ω a
  obtain ⟨U,hU,hu⟩ := carried A ω (depth j) j
  refine ⟨insert j U,(card_insert_le _ _).trans ((Nat.succ_le_succ hU).trans (depth_lt j)),?_⟩
  intro x y he
  unfold labels labelAt
  have ht := hu x y (fun i hi => he _ (mem_insert_of_mem hi))
  dsimp only [j] at ht ⊢
  rw [ht,he _ (mem_insert_self j U)]

abbrev Bit (n : ℕ) := Color × Fin n

def input (j : Row H l n) (c : Color) : Bit n := (c,ω (c,j.1) j.2)
def system (j : Row H l n) := univ.image (input ω j)

omit [Group H] in
lemma active (j : Row H l n) (c : Color) (v : Fin n) :
    (c,v) ∈ system ω j ↔ ω (c,j.1) j.2 = v := by
  simp [system,input]

omit [Group H] in
lemma inject (j : Row H l n) : Function.Injective (input ω j) :=
  fun _ _ h => congrArg (fun z : Bit n => z.1) h

def word (y : Cube (Bit n)) : Cube (Tile H l n) := fun i => y (i.1.1,i.1.2.2)

lemma encoded [DecidableEq H] (hg : 2 ≤ g) (y : Cube (Bit n)) :
    (plan A ω hg).RealizesInput (evaluate (system ω) y) (word y) := by
  refine ⟨fun i => rfl,?_⟩
  intro j
  rw [Plan.parity_eq,evaluate,system,parity,parity,sum_image (inject ω j).injOn]
  rfl

end Layered

end FixedHost.Rank.Paired
