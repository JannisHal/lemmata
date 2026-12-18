module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Bridges
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Maintain a budget on every nonempty union of cycles. Joining two
cycles spends one reserve of two new legs. The final global bound
does not require defining a quotient type for the components.
-/
variable {V : Type} {p : Equiv.Perm V} {G : SimpleGraph V} {S T : Finset V} {u v : V}
    {g : ℕ} {q : V → ℕ}

def extra (G : SimpleGraph V) (x y : V) : ℕ :=
  if (near G).cheap x y then 0 else 1

@[simp] lemma extra_zero {x y : V} (h : G.Adj x y) : extra G x y = 0 := by
  simp [extra,h]

lemma extra_le (G : SimpleGraph V) (x y : V) : extra G x y ≤ 1 := by
  unfold extra
  split <;> decide

def Paid (G : SimpleGraph V) (g : ℕ) (q : V → ℕ) (p : Equiv.Perm V) : Prop :=
  ∀ S : Finset V, S.Nonempty → Stable p S →
    g*(2+∑ x ∈ S, extra G x (p x)) ≤ 2*∑ x ∈ S, q x

def Funded (g : ℕ) (q : V → ℕ) (p : Equiv.Perm V) : Prop :=
  ∀ S : Finset V, S.Nonempty → Stable p S → g ≤ ∑ x ∈ S, q x

lemma Funded.paid (h : Funded g q p) (ha : ∀ i, G.Adj i (p i)) : Paid G g q p := by
  intro S hs ht
  have he (x : V) : extra G x (p x) = 0 := extra_zero (ha x)
  simp only [he,sum_const_zero,add_zero,Nat.mul_comm g]
  exact Nat.mul_le_mul_left 2 (h S hs ht)

variable [DecidableEq V]

lemma cost_change (G : SimpleGraph V) (p : Equiv.Perm V)
    (hu : u ∈ S) (hv : v ∈ S) :
    (∑ x ∈ S, extra G x (merge p u v x)) ≤ (∑ x ∈ S, extra G x (p x)) + 2 := by
  calc
    _ ≤ ∑ x ∈ S, (extra G x (p x) + (if x = u then 1 else 0) +
          (if x = v then 1 else 0)) := by
      apply sum_le_sum
      intro x _
      have h := extra_le G x (merge p u v x)
      by_cases h1 : x = u
      · rw [ite_eq_left h1]; omega
      by_cases h2 : x = v
      · rw [ite_eq_left h2]; omega
      simp [merge_else h1 h2,h1,h2]
    _ = _ := by simp [sum_add_distrib,hu,hv,add_assoc]

lemma Paid.swap (h : Paid G g q p) (ht : Stable p T) (hu : u ∈ T) (hv : v ∉ T) :
    Paid G g q (merge p u v) := by
  intro S hn hs
  obtain ⟨hs',he⟩ := merge_stable ht hu hv hs
  by_cases hm : u ∈ S
  · have hm' := he.mp hm
    have ha := h _ ⟨u,mem_inter.mpr ⟨hm,hu⟩⟩ (hs'.inter ht)
    have hb := h _ ⟨v,mem_sdiff.mpr ⟨hm',hv⟩⟩ (hs'.diff ht)
    have hh := Nat.add_le_add ha hb
    rw [← Nat.mul_add,← Nat.mul_add,sum_inter_add_sum_sdiff] at hh
    refine le_trans (Nat.mul_le_mul_left g ?_) hh
    have hd := cost_change G p hm hm'
    have hc := sum_inter_add_sum_sdiff S T (fun x => extra G x (p x))
    omega
  · have hh : (∑ x ∈ S, extra G x (merge p u v x)) = ∑ x ∈ S, extra G x (p x) :=
      sum_congr rfl fun _ hx => by
        rw [merge_else (ne_of_mem_of_not_mem hx hm) (ne_of_mem_of_not_mem hx (mt he.mpr hm))]
    rw [hh]
    exact h S hn hs'

end FixedHost.Rank.Graphic
