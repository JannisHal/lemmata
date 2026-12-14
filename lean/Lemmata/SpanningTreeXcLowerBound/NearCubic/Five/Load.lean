module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Bank

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The first label of a pair is known as soon as we use a backup rule.
Its contribution has one fewer logarithm than the main rule's.
-/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {ρ : ℝ} {z : V} {w : Bank V} {D : Rule V}

def costAt (K : ℕ) (w : Bank V) (R : Finset V) (z : V) :=
  if w.active = ∅ then (0:ℝ) else
   K * test (z ∈ w.lead R) + ∑ x ∈ w.lead R ∩ w.active, test (z ∈ w.alt x R)

lemma costAt_nn (K : ℕ) (w : Bank V) (R : Finset V) (z : V) : 0 ≤ costAt K w R z := by
  unfold costAt
  split
  · exact le_rfl
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (test_nn _)) (sum_nonneg fun _ _ => test_nn _)

lemma costAt_add (w : Bank V) (z : V) (D : Rule V) (R : Finset V) (K : ℕ) (y : V)
    (hz : z ∉ w.active) : costAt K w R y ≤ costAt K (w.add z D) R y := by
  by_cases he : w.active = ∅
  · rw [costAt,ite_eq_left he]
    exact costAt_nn _ _ _ _
  simp only [costAt,Bank.add,ite_eq_right he,ite_eq_right (insert_nonempty z w.active).ne_empty]
  apply add_le_add le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (inter_subset_inter (Subset.refl (w.lead R)) (subset_insert z w.active))
    (fun _ _ _ => test_nn _))
  apply sum_le_sum
  intro x hx
  have hn : x ≠ z := by rintro rfl; exact hz (mem_inter.mp hx).2
  simp [hn]

lemma Valid.cost_sum (h : Valid w N G s a K ρ B) (R H : Finset V) :
    (∑ z ∈ H, costAt K w R z) ≤ 2*(K:ℝ)^2 := by
  by_cases he : w.active = ∅
  · simp only [costAt,ite_eq_left he,sum_const_zero]
    positivity
  have hm := ((h.main he).1 R).1
  have hh (D : Finset V) (hd : D.card ≤ K) : (∑ z ∈ H, test (z ∈ D)) ≤ (K:ℝ) := by
    rw [test_count,filter_mem_eq_inter]
    exact_mod_cast (card_le_card inter_subset_right).trans hd
  have h₁ := mul_le_mul_of_nonneg_left (hh _ hm) (Nat.cast_nonneg (α := ℝ) K)
  have h₂ := sum_le_sum (s := w.lead R ∩ w.active)
    (fun x hx => hh _ (((h.other x (mem_inter.mp hx).2).1 R).1))
  rw [sum_const,nsmul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card (inter_subset_left (s₂ := w.active))).trans hm))
    (Nat.cast_nonneg (α := ℝ) K)
  simp only [costAt,ite_eq_right he]
  rw [sum_add_distrib,← mul_sum,sum_comm (s := H) (t := w.lead R ∩ w.active)]
  linarith

def load (N : Finset V) (K : ℕ) (w : Bank V) (z : V) :=
  ber N (7/8) (fun R => costAt K w R z)

lemma load_nn (N : Finset V) (K : ℕ) (w : Bank V) (z : V) : 0 ≤ load N K w z :=
  ber_nonneg (by norm_num) (by norm_num) (fun _ _ => costAt_nn _ _ _ _)

lemma Valid.load_sum (h : Valid w N G s a K ρ B) (H : Finset V) :
    (∑ z ∈ H, load N K w z) ≤ 2*(K:ℝ)^2 := by
  unfold load
  rw [← ber_sum]
  refine le_trans ?_ (ber_const N (7/8) _).le
  exact ber_mono (by norm_num) (by norm_num) fun R _ => h.cost_sum R H

lemma load_add (N : Finset V) (K : ℕ) (w : Bank V) (z : V) (D : Rule V) (y : V)
    (hz : z ∉ w.active) : load N K w y ≤ load N K (w.add z D) y :=
  ber_mono (by norm_num) (by norm_num) fun R _ => costAt_add _ _ _ R _ _ hz

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
