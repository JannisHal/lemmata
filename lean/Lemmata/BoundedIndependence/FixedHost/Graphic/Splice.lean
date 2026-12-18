module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Order
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Join a cycle cover into one circuit with short legs. When q marks
one representative per cycle and g = 1, the cost is at most the
number of vertices plus twice the number of cycles minus two.
Any additive lower bound on the mass of a cycle also works.
-/
variable {V : Type} [DecidableEq V] [Fintype V] {p : Equiv.Perm V}
    {G : SimpleGraph V} {q : V → ℕ} {g : ℕ}

lemma short_circuit (h : Single p) (hV : 3 ≤ Fintype.card V)
    (hs : ∀ i, G.dist i (p i) ≤ 2) : Short G (circuit h hV) := by
  intro i j hh
  change 0 < steps p i j at hh
  by_cases he : p i = j
  · rw [← he]
    exact hs i
  have he' : p j = i := by
    by_contra hn
    simp [steps,arc,he,hn] at hh
  rw [SimpleGraph.dist_comm,← he']
  exact hs j

lemma price_circuit (h : Single p) (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    (circuit h hV).twiceCost (near G) =
      2*(Fintype.card V + ∑ x, extra G x (p x)) := by
  let f := fun x y => if (near G).cheap x y then 1 else 2
  have hs (x y : V) : f x y = f y x := by unfold f; rw [(near G).symm]
  have hh : (∑ x, ∑ y, f x y * arc p y x) = ∑ x, ∑ y, f x y * arc p x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs]
  have he (x : V) : f x (p x) = 1 + extra G x (p x) := by
    unfold f extra
    split <;> decide
  change (∑ x, ∑ y, f x y * (arc p x y + arc p y x)) = _
  simp only [mul_add,sum_add_distrib,hh]
  rw [← two_mul]
  simp [arc,he,sum_add_distrib,mul_add]

omit [DecidableEq V] in
theorem splice (hV : 3 ≤ Fintype.card V) (hc : G.Connected) (hg : AtMostThree G)
    (hp : ∀ i, G.Adj i (p i)) (hne : ∀ i, p i ≠ p.symm i) (hq : Funded g q p) :
    ∃ (C : Circuit V) (n : ℕ), Short G C ∧ g*(2+n) ≤ 2*∑ i, q i ∧
      C.twiceCost (near G) = 2*(Fintype.card V+n) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r,hr,hf,hs⟩ := one_cycle hc hg hp hne hq
  exact ⟨circuit hr hV,_,short_circuit hr hV hs,
    hf _ univ_nonempty (fun _ => by simp),price_circuit hr hV G⟩

end FixedHost.Rank.Graphic
