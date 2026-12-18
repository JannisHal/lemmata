module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Test
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

/-!
A quantitative conditional rank lower bound from a single approximation
estimate. No separate factor normalization and no density restriction.
-/
variable {I X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]

structure NNFactors (M : X → Y → ℝ) (R : Type) [Fintype R] where
  left : R → X → ℝ
  right : R → Y → ℝ
  left_nn : ∀ i x, 0 ≤ left i x
  right_nn : ∀ i y, 0 ≤ right i y
  value : ∀ x y, M x y = ∑ i, left i x * right i y

variable {M : X → Y → ℝ}

omit [Fintype X] [Fintype Y] in
lemma NNFactors.pointwise (F : NNFactors M R) (i : R) (x : X) (y : Y) :
    F.left i x * F.right i y ≤ M x y := by
  rw [F.value]
  exact single_le_sum (f := fun j => F.left j x * F.right j y)
    (fun j _ => mul_nonneg (F.left_nn j x) (F.right_nn j y)) (mem_univ i)

variable [Nonempty X] [Nonempty Y]

lemma NNFactors.size (F : NNFactors M R) (hM : ∀ x y, M x y ≤ 1) (i : R) :
    square (F.left i) * square (F.right i) ≤ 1 := by
  rw [square,square,Fintype.expect_mul_expect]
  apply expect_le univ_nonempty
  intro x _
  apply expect_le univ_nonempty
  intro y _
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (F.left_nn i x) (F.right_nn i y))
    ((F.pointwise i x y).trans (hM x y))

variable [DecidableEq I] [Fintype I] {φ : X → Cube I} {ψ : Y → Cube I}
    {d t : ℕ} {s ε η : ℝ}

theorem NNFactors.test (F : NNFactors M R) (hM : ∀ x y, M x y ≤ 1)
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (he : 0 ≤ ε) (h : PositiveApprox I d s ε) :
    -(2*ε) * Fintype.card R ≤ signed φ ψ d s M := by
  let T := fun (i : R) (x : X) (y : Y) => F.left i x * F.right i y
  have heq : M = fun x y => ∑ i, T i x y := funext fun x => funext (F.value x)
  have hc : (∑ _ : R, -(2*ε)) = -(2*ε) * Fintype.card R := by simp [mul_comm]
  rw [heq,signed_sum,← hc]
  refine sum_le_sum ?_
  intro i _
  unfold T
  rw [signed_mul]
  exact lower_pair hφ hψ hd hs hs' he h _ _ (F.left_nn i) (F.right_nn i) (F.size hM i)

variable [Nonempty I]

/-- At correlation s the detected gap is η−(1−s²)/2. -/
theorem rank_test (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hd' : 1 ≤ d) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : 0 ≤ ε) (h : PositiveApprox I d s ε)
    (F : NNFactors (fun x y => gap η (φ x) (ψ y)) R) :
    η - (1-s^2)/2 ≤ 2*ε * Fintype.card R := by
  have hl := F.test (fun _ _ => gap_le_one _ _ hη) hφ hψ hd hs hs' he h
  rw [signed_gap s hφ hψ hd hd' η] at hl
  linarith

/-- At s=1−η/2 the rank is at least (η+η²/4)/(4ε).
    The only analytic input is PositiveApprox at the specified d,s,ε. -/
theorem nonnegative_rank (hφ : UniformTo φ t) (hψ : UniformTo ψ t)
    (hd : 2*d ≤ t) (hd' : 1 ≤ d) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (he : 0 ≤ ε) (h : PositiveApprox I d (1-η/2) ε)
    (F : NNFactors (fun x y => gap η (φ x) (ψ y)) R) :
    η + η^2/4 ≤ 4*ε * Fintype.card R := by
  have ht := rank_test hφ hψ hd hd' hη (by linarith : 0 ≤ 1-η/2) (by linarith) he h F
  linarith

end FixedHost.Rank
