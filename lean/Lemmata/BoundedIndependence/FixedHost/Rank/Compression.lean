module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Characters
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

/-!
A sufficient approximation assumption for the LP case. Only the low
coefficients of the approximant are compared, and nonnegativity on the
cube suffices. No analytic estimate is postulated as an axiom.
-/
variable {I X Y : Type} [DecidableEq I] [Fintype I]

def PositiveApprox (I : Type) [DecidableEq I] [Fintype I] (d : ℕ) (s ε : ℝ) : Prop :=
  ∀ q : Cube I → ℝ, (∀ x, 0 ≤ q x) →
    ∃ a : Finset I → ℝ, (∀ x, 0 ≤ poly d a x) ∧
      (∑ u ∈ low I d, (damp s (coeff id q) u - a u)^2) ≤ ε^2 * square q

def noise (s : ℝ) (q : Cube I → ℝ) :=
  poly (Fintype.card I) (damp s (coeff id q))

lemma low_of_mem {u : Finset I} : u ∈ low I (Fintype.card I) :=
  (mem_low _ _).mpr (card_le_univ u)

/-- A full L² approximation with a nonnegative polynomial implies the
    low-coefficient form used by the rank argument. -/
theorem of_full_approx {d : ℕ} {s ε : ℝ}
    (h : ∀ q : Cube I → ℝ, (∀ x, 0 ≤ q x) →
      ∃ a : Finset I → ℝ, (∀ x, 0 ≤ poly d a x) ∧
        square (fun x => noise s q x - poly d a x) ≤ ε^2 * square q) :
    PositiveApprox I d s ε := by
  intro q hq
  obtain ⟨a,ha,he⟩ := h q hq
  refine ⟨a,ha,le_trans ?_ he⟩
  let f := fun x => noise s q x - poly d a x
  refine le_trans (le_of_eq ?_) ((cube_uniform (2*d)).bessel le_rfl f)
  refine sum_congr rfl ?_
  intro u hu
  have hh : coeff id f u = damp s (coeff id q) u - a u := by
    have hc : coeff (id : Cube I → Cube I) (noise s q) u = _ :=
      (cube_uniform (2*Fintype.card I)).coeff_poly le_rfl _ low_of_mem
    have hp : coeff (id : Cube I → Cube I) (poly d a) u = a u :=
      (cube_uniform (2*d)).coeff_poly le_rfl _ hu
    change (𝔼 x, (noise s q x - poly d a x)*chi u x) = _
    simp only [sub_mul,expect_sub_distrib]
    exact congrArg₂ (· - ·) hc hp
  rw [hh]

variable [Fintype X] [Fintype Y]

def smear (φ : X → Cube I) (d : ℕ) (s : ℝ) (f : X → ℝ) :=
  poly d (damp s (coeff φ f))

lemma smear_pair (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ) (s : ℝ)
    (f : X → ℝ) (g : Y → ℝ) :
    dot (smear φ d s f) (smear ψ d s g) =
      ∑ u ∈ low I d, (s^u.card)^2 * (coeff φ f u * coeff ψ g u) := by
  have he := (cube_uniform (2*d) (I := I)).inner_poly le_rfl
    (damp s (coeff φ f)) (damp s (coeff ψ g))
  refine he.trans (sum_congr rfl ?_)
  intro u _
  unfold damp
  ring

lemma smear_dual (φ : X → Cube I) (d : ℕ) (s : ℝ) (f : X → ℝ)
    (q : Cube I → ℝ) (a : Finset I → ℝ) :
    dot (smear φ d s f) q - dot f (fun x => poly d a (φ x)) =
      ∑ u ∈ low I d, (damp s (coeff id q) u-a u)*coeff φ f u := by
  rw [dot_comm (smear _ _ _ _)]
  have he : dot q (smear φ d s f) =
      ∑ u ∈ low I d, damp s (coeff φ f) u * coeff id q u := dot_poly id q d _
  rw [he,dot_poly,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold damp; ring

variable [Nonempty X] {φ : X → Cube I} {d t : ℕ} {s ε : ℝ}

lemma norm_smear (hφ : UniformTo φ t) (hd : 2*d ≤ t) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (f : X → ℝ) : square (smear φ d s f) ≤ square f := by
  rw [← self_dot,smear_pair]
  refine le_trans (sum_le_sum ?_) (hφ.bessel hd f)
  intro u _
  rw [← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_nonneg hs _) (pow_le_one₀ hs hs'))

def negPart {Z : Type} (f : Z → ℝ) (x : Z) := max (-f x) 0
def posPart {Z : Type} (f : Z → ℝ) (x : Z) := max (f x) 0

omit [Nonempty X] in
lemma neg_inner (f : X → ℝ) : dot f (negPart f) = -square (negPart f) := by
  rw [dot,square,← expect_neg_distrib]
  refine expect_congr rfl ?_
  intro i _
  unfold negPart
  rcases le_total (-f i) 0 with h|h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

omit [Nonempty X] in
lemma norm_pos (f : X → ℝ) : square (posPart f) ≤ square f := by
  refine expect_le_expect ?_
  intro i _
  unfold posPart
  rcases le_total (f i) 0 with h|h
  · rw [max_eq_right h]
    simpa using sq_nonneg (f i)
  · rw [max_eq_left h]

/-- Test the negative part without dividing by its norm. -/
lemma norm_neg (hφ : UniformTo φ t) (hd : 2*d ≤ t) (h : PositiveApprox I d s ε)
    (f : X → ℝ) (hf : ∀ i, 0 ≤ f i) :
    square (negPart (smear φ d s f)) ≤ ε^2 * square f := by
  let q := negPart (smear φ d s f)
  obtain ⟨a,ha,he⟩ := h q (fun _ => le_max_right _ _)
  let L := dot f (fun i => poly d a (φ i))
  have hL : 0 ≤ L := dot_nn _ _ hf (fun i => ha (φ i))
  have hq := square_nonneg q
  have hn : (-square q - L)^2 ≤ ε^2 * square q * square f := by
    have ht := sum_mul_sq_le_sq_mul_sq (low I d)
      (fun u => damp s (coeff id q) u - a u) (coeff φ f)
    have h1 : dot (smear φ d s f) q = -square q := neg_inner _
    rw [← smear_dual,h1] at ht
    exact ht.trans (mul_le_mul he (hφ.bessel hd f) (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hq))
  change square q ≤ _
  by_cases hv : square q = 0
  · rw [hv]
    exact mul_nonneg (sq_nonneg _) (square_nonneg _)
  have hc : 0 < square q := lt_of_le_of_ne hq (Ne.symm hv)
  apply le_of_mul_le_mul_left _ hc
  nlinarith [mul_nonneg hq hL,sq_nonneg L]

omit [Nonempty X] in
lemma split_pair (f g : X → ℝ) :
    - dot (negPart f) g - dot (posPart f) (negPart g) ≤ dot f g := by
  unfold dot
  rw [← expect_neg_distrib,← expect_sub_distrib]
  refine expect_le_expect ?_
  intro i _
  have hx : f i = posPart f i - negPart f i := by
    unfold posPart negPart
    rcases le_total (f i) 0 with h|h
    · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  have hg : 0 ≤ g i + negPart g i := by
    unfold negPart
    linarith [le_max_left (-g i) 0]
  have hp : 0 ≤ posPart f i := le_max_right _ _
  rw [hx]
  nlinarith [mul_nonneg hp hg]

variable [Nonempty Y] {ψ : Y → Cube I}

/-- The product norm premise follows for each nonnegative term of any
    factorization of a matrix with entries in [0,1]. -/
theorem lower_pair (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (he : 0 ≤ ε) (h : PositiveApprox I d s ε)
    (f : X → ℝ) (g : Y → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hb : square f * square g ≤ 1) :
    -(2*ε) ≤ dot (smear φ d s f) (smear ψ d s g) := by
  let a := smear φ d s f
  let b := smear ψ d s g
  have hn : dot (negPart a) b ^ 2 ≤ ε^2 := by
    refine le_trans (cauchy _ _) ?_
    have h1 := mul_le_mul (norm_neg hφ hd h f hf) (norm_smear hψ hd hs hs' g)
      (square_nonneg _) (mul_nonneg (sq_nonneg _) (square_nonneg _))
    exact h1.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (sq_nonneg _) hb)
  have hp : dot (posPart a) (negPart b) ^ 2 ≤ ε^2 := by
    refine le_trans (cauchy _ _) ?_
    have h1 := mul_le_mul ((norm_pos a).trans (norm_smear hφ hd hs hs' f))
      (norm_neg hψ hd h g hg) (square_nonneg _) (square_nonneg _)
    exact h1.trans (by rw [mul_left_comm]; exact mul_le_of_le_one_right (sq_nonneg _) hb)
  have hn' : dot (negPart a) b ≤ ε := by nlinarith
  have hp' : dot (posPart a) (negPart b) ≤ ε := by nlinarith
  exact le_trans (by linarith) (split_pair a b)

end FixedHost.Rank
