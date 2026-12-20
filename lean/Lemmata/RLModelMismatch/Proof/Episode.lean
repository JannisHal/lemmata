module

public import Lemmata.RLModelMismatch.Proof.Overlap
public import Lemmata.RLModelMismatch.Proof.ProjectedSample

@[expose] public section

namespace Lemmata.RLModelMismatch
open Lemmata.RL Function
noncomputable section

variable {S A J : Type*} [Fintype S] [Fintype J] {M : Simulator S A} {π : S → A} {r : ℝ}

/-- A finite law of paths with a bounded stopping time. The trajectory can be filled
in past the stopping time; all weights there will be zero. Conditional transition
laws are tested against every real statistic of the prefix through the current state. -/
structure Rollout (M : Simulator S A) (π : S → A) (J : Type*) [Fintype J] where
  p : J → ℝ
  prob : IsProbabilityRow p
  state : ℕ → J → S
  cap : ℕ
  stop : J → ℕ
  bounded : ∀ j, stop j ≤ cap
  stopping : ∀ t j k, (∀ l ≤ t, state l j = state l k) → (t < stop j ↔ t < stop k)
  transition : ∀ t < cap, ∀ w : J → ℝ,
    (∀ j k, (∀ l ≤ t, state l j = state l k) → w j = w k) → ∀ f : StateValues S,
    ∑ j, p j * (w j * f (state (t+1) j)) =
      ∑ j, p j * (w j * rowDot (M.nominal (state t j,π (state t j))) f)

/-- `fresh` mass can enter coordinate `i` only at visits to `i`. The carried part can
be reduced or reset based on the newly reached state, but cannot exceed the indicated
fraction of the last total. Both weights are chosen before the next transition. -/
structure Episode (M : Simulator S A) (π : S → A) (J : Type*) [Fintype J] (r : ℝ)
    extends Rollout M π J where
  fresh : ℕ → S → J → ℝ
  carry : ℕ → S → J → ℝ
  initial : ∀ i j, carry 0 i j = 0
  nonneg : ∀ t i j, 0 ≤ fresh t i j ∧ 0 ≤ carry t i j
  visit : ∀ t i j, state t j ≠ i → fresh t i j = 0
  fade : ∀ t i j, carry (t+1) i j ≤ M.discount*r*(fresh t i j + carry t i j)
  predictable : ∀ t i j k, (∀ l ≤ t, state l j = state l k) →
    fresh t i j = fresh t i k ∧ carry t i j = carry t i k
  stopped : ∀ t i j, stop j ≤ t → fresh t i j = 0 ∧ carry t i j = 0

namespace Episode
variable (Z : Episode M π J r) (C : Uncertainty M)

def z (t : ℕ) (i : S) (j : J) := Z.fresh t i j + Z.carry t i j

def total (i : S) (j : J) := ∑ t ∈ Finset.range Z.cap, Z.z t i j

def additions (i : S) (j : J) := ∑ t ∈ Finset.range Z.cap, Z.fresh t i j

def mass (i : S) := rowDot Z.p (Z.additions i)

def error (x : StateValues S) (t : ℕ) (j : J) :=
  Exploration.tdError C π x (Z.state t j,Z.state (t+1) j)

/-- The sum actually added to a coordinate before multiplying by the episode step. -/
def increment (x : StateValues S) (i : S) (j : J) :=
  ∑ t ∈ Finset.range Z.cap, Z.z t i j * Z.error C x t j

theorem stopped_sum (x : StateValues S) (i : S) (j : J) :
    Z.increment C x i j = ∑ t ∈ Finset.range (Z.stop j), Z.z t i j * Z.error C x t j := by
  symm
  apply Finset.sum_subset (Finset.range_mono (Z.bounded j))
  intro t _ ht
  obtain ⟨ha,hb⟩ := Z.stopped t i j (le_of_not_gt (fun h => ht (Finset.mem_range.mpr h)))
  rw [z,ha,hb,add_zero,zero_mul]

lemma z_nonneg (t i j) : 0 ≤ Z.z t i j := add_nonneg (Z.nonneg ..).1 (Z.nonneg ..).2

lemma additions_le (i j) : Z.additions i j ≤ Z.total i j :=
  Finset.sum_le_sum fun t _ => le_add_of_nonneg_right (Z.nonneg t i j).2

lemma mass_bounds {B : ℝ} (hb : ∀ i j, Z.total i j ≤ B) (i) : 0 ≤ Z.mass i ∧ Z.mass i ≤ B := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (Z.prob.1 _) (Finset.sum_nonneg fun t _ => (Z.nonneg ..).1)
  · apply (rowDot_mono_right Z.prob.1 (show Z.additions i ≤ fun _ => B from fun j =>
      (Z.additions_le i j).trans (hb i j))).trans
    rw [rowDot,← Finset.sum_mul,Z.prob.2,one_mul]

/-- The expected update vanishes at the one-step solution, by predictability of
eligibility, not because the sampled TD error is zero on each realized transition. -/
theorem fixed {v : StateValues S} (hv : IsFixedPt (M.bellmanPolicy C.proxyOffsets π) v) (i : S) :
    rowDot Z.p (Z.increment C v i) = 0 := by
  simp only [rowDot,increment,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  have hz := Z.transition t (Finset.mem_range.mp ht) (Z.z t i) (fun j k h =>
    congrArg₂ (· + ·) (Z.predictable t i j k h).1 (Z.predictable t i j k h).2) v
  have he (j) : Z.error C v t j = M.discount *
      (v (Z.state (t+1) j) - rowDot (M.nominal (Z.state t j,π (Z.state t j))) v) := by
    have hb := congrFun hv.eq (Z.state t j)
    rw [Simulator.bellmanPolicy,Simulator.bellmanRows_apply] at hb
    simp only [error,Exploration.tdError]; linarith only [hb]
  calc
    _ = M.discount * ((∑ j, Z.p j * (Z.z t i j * v (Z.state (t+1) j))) -
        ∑ j, Z.p j * (Z.z t i j * rowDot (M.nominal (Z.state t j,π (Z.state t j))) v)) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; rw [he]; ring
    _ = 0 := by rw [hz,sub_self,mul_zero]

/-- After removing the nominal part used to pay for the next carried subtraction,
all remaining sampled continuation coefficients are nonnegative. -/
def paired (x : StateValues S) (t : ℕ) (i : S) (j : J) :=
  Z.z t i j * C.remainder π r x (Z.state t j) +
    (M.discount*r*Z.z t i j - Z.carry (t+1) i j) * x (Z.state (t+1) j)

private lemma pair_shift (x : StateValues S) (i : S) (j : J) :
    Z.additions i j * x i + Z.increment C x i j =
      ∑ t ∈ Finset.range Z.cap, (Z.paired C x t i j + M.discount*(1-r) *
        (Z.z t i j * x (Z.state (t+1) j) - Z.z t i j * rowDot (M.nominal (Z.state t j,π (Z.state t j))) x)) := by
  let f := fun t => Z.carry t i j * x (Z.state t j)
  have he : ∑ t ∈ Finset.range Z.cap, (f (t+1)-f t) = 0 := by
    rw [Finset.sum_range_sub]; simp [f,Z.initial,(Z.stopped _ i j (Z.bounded j)).2]
  rw [← sub_zero (Z.additions i j * x i + _),← he,additions,increment,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hh : Z.fresh t i j * x i = Z.fresh t i j * x (Z.state t j) := by
    by_cases h : Z.state t j = i
    · rw [h]
    · rw [Z.visit t i j h,zero_mul,zero_mul]
  rw [hh]
  simp only [error,Exploration.tdError,f,paired,z,Uncertainty.remainder]; ring

/-- Exact cancellation in expectation, including the last transition of a stopped path. -/
theorem cancellation (x : StateValues S) (i : S) :
    Z.mass i * x i + rowDot Z.p (Z.increment C x i) =
      rowDot Z.p (fun j => ∑ t ∈ Finset.range Z.cap, Z.paired C x t i j) := by
  let a := fun t j => Z.z t i j * x (Z.state (t+1) j)
  let b := fun t j => Z.z t i j * rowDot (M.nominal (Z.state t j,π (Z.state t j))) x
  have hh : ∑ j, Z.p j * (∑ t ∈ Finset.range Z.cap, M.discount*(1-r)*(a t j-b t j)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t ht
    have he : ∑ j, Z.p j * a t j = ∑ j, Z.p j * b t j := Z.transition t (Finset.mem_range.mp ht)
      (Z.z t i) (fun j k h => congrArg₂ (· + ·) (Z.predictable t i j k h).1 (Z.predictable t i j k h).2) x
    simp only [mul_left_comm (Z.p _) (M.discount*(1-r)),← Finset.mul_sum]
    simp only [mul_sub (Z.p _),Finset.sum_sub_distrib,he,sub_self,mul_zero]
  calc
    _ = ∑ j, Z.p j * (Z.additions i j * x i + Z.increment C x i j) := by
      simp only [mass,rowDot,Finset.sum_mul,mul_add,Finset.sum_add_distrib,mul_assoc]
    _ = _ := by
      simp only [Z.pair_shift C,Finset.sum_add_distrib,mul_add]
      exact add_eq_of_eq_sub (by rw [show _ = (0:ℝ) from hh,sub_zero]; rfl)

end Episode
end
end Lemmata.RLModelMismatch
