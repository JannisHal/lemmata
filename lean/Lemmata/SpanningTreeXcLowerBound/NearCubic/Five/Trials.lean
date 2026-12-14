module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Draw

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The auxiliary sets can be avoided at any prescribed label, at
cost proportional to their size divided by the panel size. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {x y z : V}

lemma test_or (P Q : Prop) : test (P ∨ Q) ≤ test P + test Q := by
  by_cases h : P ∨ Q
  · rcases h with h | h
    · exact (test_le _).trans (le_add_of_le_of_nonneg (yes h).ge (test_nn _))
    · exact (test_le _).trans (le_add_of_nonneg_of_le (test_nn _) (yes h).ge)
  · rw [no h]
    exact add_nonneg (test_nn _) (test_nn _)

lemma layer_charge (hm : m ≤ G.card) (v : V) :
    layer G m (fun S => test (v ∈ S)) ≤ m/(G.card:ℝ) := by
  by_cases hv : v ∈ G
  · exact (layer_hit hm hv).le
  have h : layer G m (fun S => test (v ∈ S)) = 0 :=
    (layer_congr (g := fun _ => 0)
      (fun _ hh => no (fun he => hv ((mem_powersetCard.mp hh).1 he)))).trans (layer_const hm 0)
  rw [h]
  positivity

def Trial.pad (u : Trial V) := u.extraF ∪ u.extraW

def padFee (a s : ℕ) := 8*(a:ℝ)/s

lemma padFee_nn (a s : ℕ) : 0 ≤ padFee a s := by unfold padFee; positivity

lemma Panel.pad_charge (p : Panel F W s) (ha : 4*a ≤ s) (N : Finset V) (z : V) :
    trial N F W a (fun u => test (z ∈ u.pad)) ≤ padFee a s := by
  have hf := ha.trans p.signal.ge
  have hw := ha.trans p.reserve.ge
  have hh (u : Trial V) (_ : Fits N F W a u) :
      test (z ∈ u.pad) ≤ test (z ∈ u.extraF) + test (z ∈ u.extraW) := by
    rw [Trial.pad,mem_union]
    exact test_or _ _
  refine (trial_mono hh).trans ?_
  rw [trial_add]
  simp only [trial,layer_const hw,layer_const hf,ber_const]
  refine (add_le_add (layer_charge hf z) (layer_charge hw z)).trans ?_
  rw [p.signal,p.reserve,padFee]
  push_cast
  apply le_of_eq
  ring

def obstruction (x y : V) (u : Trial V) := test (x ∈ u.pad) + test (y ∈ u.pad)

lemma ob_nn (x y : V) (u : Trial V) : 0 ≤ obstruction x y u :=
  add_nonneg (test_nn _) (test_nn _)

lemma Panel.pad_ob (p : Panel F W s) (ha : 4*a ≤ s) (N : Finset V) (x y : V) :
    trial N F W a (obstruction x y) ≤ 2*padFee a s := by
  unfold obstruction
  rw [trial_add,two_mul]
  exact add_le_add (p.pad_charge ha _ _) (p.pad_charge ha _ _)

lemma no_ob {u : Trial V} (h : obstruction x y u < 1) : x ∉ u.pad ∧ y ∉ u.pad :=
  ⟨fun hx => not_lt.mpr (le_add_of_le_of_nonneg (yes hx).ge (test_nn _)) h,
    fun hy => not_lt.mpr (le_add_of_nonneg_of_le (test_nn _) (yes hy).ge) h⟩

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
