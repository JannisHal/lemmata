module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Compression
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

/-!
A signed test against an entire table. It evaluates exactly on each
rank-one term and exactly on the shifted mismatch matrix.
-/
variable {I X Y R : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y]

def bitCost (a b : Bool) : ℝ := if a = b then 0 else 1

@[simp] lemma bit_sign (a b : Bool) : bitCost a b = 1/2 - (1/2)*sign a*sign b := by
  cases a <;> cases b <;> simp [bitCost,sign] <;> ring

def gap (η : ℝ) (x y : Cube I) : ℝ := (𝔼 i, bitCost (x i) (y i)) - η

def signed (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ) (s : ℝ)
    (M : X → Y → ℝ) :=
  ∑ u ∈ low I d, (s^u.card)^2 *
    (𝔼 x, 𝔼 y, M x y * chi u (φ x) * chi u (ψ y))

variable (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ) (s : ℝ)

lemma signed_mul (f : X → ℝ) (g : Y → ℝ) :
    signed φ ψ d s (fun x y => f x * g y) = dot (smear φ d s f) (smear ψ d s g) := by
  rw [signed,smear_pair]
  refine sum_congr rfl ?_
  intro u _
  unfold coeff dot
  rw [Fintype.expect_mul_expect]
  congr 1
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

lemma signed_sum [Fintype R] (M : R → X → Y → ℝ) :
    signed φ ψ d s (fun x y => ∑ i, M i x y) = ∑ i, signed φ ψ d s (M i) := by
  simp only [signed,sum_mul,expect_sum_comm,mul_sum]
  exact sum_comm

lemma signed_expect [Fintype R] (M : R → X → Y → ℝ) :
    signed φ ψ d s (fun x y => 𝔼 i, M i x y) = 𝔼 i, signed φ ψ d s (M i) := by
  unfold signed
  rw [expect_sum_comm]
  refine sum_congr rfl ?_
  intro u _
  simp only [expect_mul,← mul_expect]
  congr 1
  rw [expect_comm (ι := R) (κ := X)]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

lemma signed_diff (c e : ℝ) (F G : X → Y → ℝ) :
    signed φ ψ d s (fun x y => c*F x y - e*G x y) =
      c*signed φ ψ d s F - e*signed φ ψ d s G := by
  unfold signed
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro u _
  simp only [sub_mul,expect_sub_distrib,mul_assoc,← mul_expect _ _ c,← mul_expect _ _ e]
  ring

variable [Nonempty X] [Nonempty Y] {φ : X → Cube I} {ψ : Y → Cube I} {d t : ℕ}

lemma signed_char (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    {w : Finset I} (hw : w ∈ low I d) :
    signed φ ψ d s (fun x y => chi w (φ x) * chi w (ψ y)) = (s^w.card)^2 := by
  rw [signed_mul φ ψ d s (fun x => chi w (φ x)) (fun y => chi w (ψ y)),smear_pair]
  have hc : ∀ u ∈ low I d,
      coeff φ (fun x => chi w (φ x)) u * coeff ψ (fun y => chi w (ψ y)) u =
        if w = u then 1 else 0 := by
    intro u hu
    have hh : w.card + u.card ≤ t := by rw [mem_low] at hw hu; omega
    unfold coeff
    rw [hφ.orth _ _ hh,hψ.orth _ _ hh]
    split <;> simp
  rw [sum_congr rfl (fun u hu => congrArg ((s^u.card)^2 * ·) (hc u hu))]
  simp [hw]

lemma signed_single (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hd' : 1 ≤ d) (η : ℝ) (i : I) :
    signed φ ψ d s (fun x y => bitCost (φ x i) (ψ y i) - η) =
      1/2 - η - s^2/2 := by
  let F := fun (x : X) (y : Y) => chi ∅ (φ x) * chi ∅ (ψ y)
  let G := fun (x : X) (y : Y) => chi {i} (φ x) * chi {i} (ψ y)
  have he : (fun x y => bitCost (φ x i) (ψ y i) - η) =
      (fun x y => (1/2-η)*F x y - (1/2)*G x y) := by
    funext x y
    simp only [bit_sign,F,G,chi_empty,chi_single]
    ring
  have h0 : signed φ ψ d s F = (s^(∅ : Finset I).card)^2 :=
    signed_char s hφ hψ hd (by simp)
  have h1 : signed φ ψ d s G = (s^({i} : Finset I).card)^2 :=
    signed_char s hφ hψ hd (by simp [hd'])
  rw [he,signed_diff,h0,h1]
  simp
  ring

lemma signed_gap [Nonempty I] (hφ : UniformTo φ t) (hψ : UniformTo ψ t)
    (hd : 2*d ≤ t) (hd' : 1 ≤ d) (η : ℝ) :
    signed φ ψ d s (fun x y => gap η (φ x) (ψ y)) = 1/2-η-s^2/2 := by
  let M := fun (i : I) (x : X) (y : Y) => bitCost (φ x i) (ψ y i) - η
  have he : (fun x y => gap η (φ x) (ψ y)) = (fun x y => 𝔼 i, M i x y) := by
    funext x y
    simp [gap,M,expect_sub_distrib]
  rw [he,signed_expect]
  have hv : ∀ i, signed φ ψ d s (M i) = 1/2-η-s^2/2 :=
    signed_single s hφ hψ hd hd' η
  simp only [hv,Fintype.expect_const]

omit [DecidableEq I] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
lemma gap_le_one [Nonempty I] (x y : Cube I) {η : ℝ} (h : 0 ≤ η) : gap η x y ≤ 1 := by
  exact le_trans (sub_le_self _ h) (expect_le univ_nonempty fun _ _ => by
    unfold bitCost; split <;> simp)

end FixedHost.Rank
