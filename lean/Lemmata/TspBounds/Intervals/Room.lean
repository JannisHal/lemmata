module

public import Lemmata.TspBounds.Intervals.Line

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A constraint on all contiguous intervals gives exactly the state
transition needed for the upper bound. Indices start at zero. -/
namespace Intervals
open Finset

def mark {l : ℕ} (b : Bits l) (i : ℕ) := if h : i < l then (b ⟨i,h⟩).toNat else 0
def flagsIn {l : ℕ} (x : Pairs l) (i j : ℕ) :=
  ∑ k, if i ≤ k.val ∧ k.val < j then hits (x k) else 0

def Legal {l : ℕ} (x : Pairs l) (b : Bits l) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ l →
    2 * mark b i + mark b j + flagsIn x i j ≤ j - i + 1

def Room {l : ℕ} (s : Bool) (x : Pairs l) (b : Bits l) : Prop :=
  ∀ j : ℕ, j ≤ l → s.toNat + mark b j + flagsIn x 0 j ≤ j+1

variable {l : ℕ} {s : Bool} {x : Pairs (l+1)} {b : Bits (l+1)}

lemma mark_zero (b : Bits (l+1)) : mark b 0 = (b 0).toNat := by simp [mark]

lemma mark_succ (b : Bits (l+1)) (j : ℕ) :
    mark b (j+1) = mark (l := l) (fun i => b i.succ) j := by
  by_cases h : j < l
  · simp [mark, h]
  · simp [mark, h]

lemma flags_succ (x : Pairs (l+1)) (i j : ℕ) :
    flagsIn x (i+1) (j+1) = flagsIn (l := l) (fun k => x k.succ) i j := by
  simp [flagsIn, Fin.sum_univ_succ]

lemma flags_head (x : Pairs (l+1)) (j : ℕ) :
    flagsIn x 0 (j+1) = hits (x 0) + flagsIn (l := l) (fun k => x k.succ) 0 j := by
  simp [flagsIn, Fin.sum_univ_succ]

lemma next_room (hr : Room s x b) (h : Legal x b) :
    load s (x 0) (b 0) ≤ 2 ∧
    Room (l := l) (decide (load s (x 0) (b 0) = 2))
      (fun i => x i.succ) (fun i => b i.succ) := by
  have ha := hr 0 (by omega)
  rw [mark_zero] at ha
  have combined (j : ℕ) (hj : j ≤ l) :
      load s (x 0) (b 0) + mark b (j+1) +
        flagsIn (l := l) (fun i => x i.succ) 0 j ≤ j+2 := by
    have hu := hr (j+1) (by omega)
    have hv := h 0 (j+1) (by omega) (by omega)
    rw [flags_head] at hu
    rw [mark_zero, flags_head] at hv
    unfold load
    omega
  have hu := combined 0 (by omega)
  refine ⟨by omega, ?_⟩
  intro j hj
  rw [← mark_succ]
  by_cases hh : load s (x 0) (b 0) = 2
  · have := combined j hj
    simp only [hh, decide_true, Bool.toNat_true]
    omega
  · simp only [hh, decide_false, Bool.toNat_false]
    cases j with
    | zero =>
      simp only [flagsIn, Nat.not_lt_zero, and_false, ite_false, sum_const_zero]
      unfold mark
      split
      · cases b _ <;> decide
      · decide
    | succ j =>
      have hw := h 1 (j+1+1) (by omega) (by omega)
      rw [flags_succ x 0 (j+1)] at hw
      omega

theorem mass_of_legal {l : ℕ} {s : Bool} {x : Pairs l} {b : Bits l}
    (h : Legal x b) (hr : Room s x b) : mass s x b = ∏ i, wt (b i) := by
  induction l generalizing s with
  | zero => simp [mass]
  | succ l ih =>
    obtain ⟨hk,ht⟩ := next_room hr h
    simp only [mass, ite_eq_left hk, Fin.prod_univ_succ]
    refine congrArg (wt (b 0) * ·) (ih ?_ ht)
    intro i j hi hj
    have hv := h (i+1) (j+1) (by omega) (by omega)
    rw [mark_succ, mark_succ b j, flags_succ] at hv
    omega

theorem count_marks {l : ℕ} {x : Pairs l} {b : Bits l} (h : Legal x b) :
    mass false x b = ∏ i, wt (b i) := by
  apply mass_of_legal h
  intro j hj
  cases j with
  | zero =>
    simp [flagsIn, mark]
    split
    · cases b _ <;> decide
    · decide
  | succ j =>
    have := h 0 (j+1) (by omega) hj
    simp only [Bool.toNat_false]
    omega

end Intervals
