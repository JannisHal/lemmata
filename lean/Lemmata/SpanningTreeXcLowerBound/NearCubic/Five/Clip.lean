module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Discount

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Select a scale after the column is known. At all singleton patterns
there is no clipping because the individual product is at most three.
On double patterns only the upper bound is needed. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k t n : ℕ} {b c : ℝ} {f : Finset V → ℝ}

def scale (n t : ℕ) := (2:ℝ)^t / (8*n)

def clipped (n : ℕ) (f : Finset V → ℝ) : ℕ → Finset V → ℝ
  | 0 => fun _ => 0
  | t+1 => fun X => min 1 (scale n t * f X)

omit [DecidableEq V] in
lemma clip_chain (n : ℕ) (hf : ∀ X, 0 ≤ f X) : Chain (clipped n f) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro i X
    have hh := hf X
    cases i with
    | zero =>
      simp only [clipped]
      exact le_min zero_le_one (by unfold scale; positivity)
    | succ i =>
      simp only [clipped]
      apply min_le_min_left
      apply mul_le_mul_of_nonneg_right _ hh
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)) (by positivity)
  · rintro (_|i) X
    · exact zero_le_one
    · exact min_le_left _ _

lemma scale_pos (hn : 0 < n) (t : ℕ) : 0 < scale n t := by
  unfold scale
  positivity

lemma scale_succ (n t : ℕ) : scale n (t+1) = 2*scale n t := by
  unfold scale
  rw [pow_succ']
  ring

lemma choose_scale (hn : 0 < n) (hb : b ≤ n) (hp : (n:ℝ)^2 ≤ 2^k) :
    ∃ t ≤ k, b ≤ 8*scale n t ∧ (scale n t ≤ 1 ∨ 4*scale n t ≤ b) := by
  have hx : ∃ i, b ≤ 8*scale n i := by
    refine ⟨k, hb.trans ?_⟩
    rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  let t := Nat.find hx
  have ht : b ≤ 8*scale n t := Nat.find_spec hx
  refine ⟨t,Nat.find_min' hx ?_,ht,?_⟩
  · rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)]
  · by_cases he : t = 0
    · left
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [he,scale,pow_zero,div_le_one (by positivity)]
      linarith
    right
    have hm : ¬ b ≤ 8*scale n (t-1) := Nat.find_min hx (show t-1 < t by omega)
    have hs : scale n t = 2*scale n (t-1) := by
      rw [← scale_succ, Nat.sub_add_cancel (show 1 ≤ t by omega)]
    linarith

omit [DecidableEq V] in
lemma scale_bound (hn : 0 < n) (hb : 0 ≤ b) (t : ℕ) (f : Finset V → ℝ) (X : Finset V) :
    b / scale n t * clipped n f (t+1) X ≤ b * f X := by
  have hp := scale_pos hn t
  refine (mul_le_mul_of_nonneg_left (min_le_right _ (scale n t * f X))
    (div_nonneg hb hp.le)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']

omit [DecidableEq V] in
lemma scale_equal (hn : 0 < n) (ht : scale n t ≤ 1 ∨ 4*scale n t ≤ b)
    {X : Finset V} (hf : 0 ≤ f X) (hf' : f X ≤ 1) (hsmall : b*f X ≤ 3) :
    b / scale n t * clipped n f (t+1) X = b * f X := by
  have hp := scale_pos hn t
  have hs : scale n t*f X ≤ 1 := by
    rcases ht with h | h
    · exact (mul_le_of_le_one_right hp.le hf').trans h
    · linarith [mul_le_mul_of_nonneg_right h hf]
  simp only [clipped,min_eq_right hs]
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
