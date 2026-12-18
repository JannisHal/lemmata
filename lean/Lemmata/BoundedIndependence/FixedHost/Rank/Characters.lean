module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
open Finset
open scoped BigOperators symmDiff

/-!
Real Walsh characters, exact moments under a finite encoding, and Bessel
compression. The encoding need not be injective. Nothing involves the
inverse density of its support in the cube.
-/
noncomputable section
namespace FixedHost.Rank

abbrev Cube (I : Type) := I → Bool
def sign (x : Bool) : ℝ := if x then -1 else 1

@[simp] lemma sign_mul (x : Bool) : sign x * sign x = 1 := by cases x <;> simp [sign]

lemma sign_add (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> simp [sign]

variable {I X : Type}

def chi (s : Finset I) (x : Cube I) : ℝ := ∏ i ∈ s, sign (x i)

@[simp] lemma chi_empty (x : Cube I) : chi ∅ x = 1 := by simp [chi]
@[simp] lemma chi_single (x : Cube I) (i : I) : chi {i} x = sign (x i) := by simp [chi]

lemma chi_add (s : Finset I) (x y : Cube I) :
    chi s (fun i => x i ^^ y i) = chi s x * chi s y := by
  simp only [chi,sign_add,prod_mul_distrib]

@[simp] lemma chi_sq (s : Finset I) (x : Cube I) : chi s x * chi s x = 1 := by
  unfold chi
  rw [← prod_mul_distrib]
  simp

def dot [Fintype X] (f g : X → ℝ) := 𝔼 i, f i * g i
def square [Fintype X] (f : X → ℝ) := 𝔼 i, (f i)^2

section Dot
variable [Fintype X] (f g : X → ℝ)
lemma square_nonneg : 0 ≤ square f := expect_nonneg fun _ _ => sq_nonneg _
lemma self_dot : dot f f = square f := by simp [square,dot,sq]
lemma dot_comm : dot f g = dot g f := by simp [dot,mul_comm]
lemma cauchy : dot f g ^ 2 ≤ square f * square g := expect_mul_sq_le_sq_mul_sq _ f g
lemma dot_nn (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) : 0 ≤ dot f g :=
  expect_nonneg fun i _ => mul_nonneg (hf i) (hg i)

lemma square_sub : square (fun i => f i - g i) = square f - 2*dot f g + square g := by
  simp only [dot,square,mul_expect,← expect_sub_distrib,← expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

end Dot

def coeff [Fintype X] (φ : X → Cube I) (f : X → ℝ) (s : Finset I) :=
  dot f (fun i => chi s (φ i))

def UniformTo [Fintype X] (φ : X → Cube I) (t : ℕ) : Prop :=
  ∀ s : Finset I, s ≠ ∅ → s.card ≤ t → (𝔼 i, chi s (φ i)) = 0

variable [DecidableEq I]

lemma card_diff (s t : Finset I) : (s ∆ t).card ≤ s.card + t.card :=
  le_trans (card_le_card symmDiff_subset_union) (card_union_le _ _)

lemma chi_diff (s t : Finset I) (x : Cube I) :
    chi s x * chi t x = chi (s ∆ t) x := by
  have he : ∀ a b : Finset I, chi a x = chi (a \ b) x * chi (a ∩ b) x := by
    intro a b
    unfold chi
    rw [← prod_union (disjoint_sdiff_inter a b), sdiff_union_inter]
  have h : chi (s ∆ t) x = chi (s \ t) x * chi (t \ s) x := by
    unfold chi
    rw [← prod_union disjoint_sdiff_sdiff]
    rfl
  rw [he s t,he t s,inter_comm t s,h,mul_mul_mul_comm,chi_sq,mul_one]

omit [DecidableEq I] in
lemma char_zero [Fintype X] (φ : X → Cube I) (s : Finset I) (τ : X ≃ X)
    (h : ∀ x, chi s (φ (τ x)) = -chi s (φ x)) :
    (𝔼 i, chi s (φ i)) = 0 := by
  have he := Fintype.expect_equiv τ (fun i => -chi s (φ i))
      (fun i => chi s (φ i)) (fun i => (h i).symm)
  rw [expect_neg_distrib] at he
  linarith

lemma UniformTo.orth [Fintype X] [Nonempty X] {φ : X → Cube I} {d : ℕ}
    (h : UniformTo φ d) (s t : Finset I) (hst : s.card + t.card ≤ d) :
    dot (fun i => chi s (φ i)) (fun i => chi t (φ i)) = if s = t then 1 else 0 := by
  by_cases he : s = t
  · subst t
    simp [dot]
  rw [ite_eq_right he]
  simp only [dot,chi_diff]
  exact h _ (mt symmDiff_eq_empty.mp he) (le_trans (card_diff _ _) hst)

variable [Fintype I]

lemma cube_uniform (d : ℕ) : UniformTo (id : Cube I → Cube I) d := by
  intro s hn _
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
  let flip := fun x : Cube I => fun j => if j = i then !(x j) else x j
  have hf : Function.Involutive flip := by
    intro x
    funext j
    by_cases h : j = i <;> simp [flip,h]
  apply char_zero _ _ hf.toPerm
  intro x
  change chi s (flip x) = -chi s x
  unfold chi
  rw [← mul_prod_erase _ (fun k => sign (flip x k)) hi,
      ← mul_prod_erase _ (fun k => sign (x k)) hi]
  have he : (∏ k ∈ s.erase i, sign (flip x k)) = ∏ k ∈ s.erase i, sign (x k) := by
    exact prod_congr rfl fun j hj => by simp [flip,(mem_erase.mp hj).1]
  rw [he]
  cases hx : x i <;> simp [flip,hx,sign]

def low (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) : Finset (Finset I) :=
  univ.filter (fun s => s.card ≤ d)

@[simp] lemma mem_low (d : ℕ) (s : Finset I) : s ∈ low I d ↔ s.card ≤ d := by
  simp [low]

def poly (d : ℕ) (a : Finset I → ℝ) (x : Cube I) := ∑ s ∈ low I d, a s * chi s x
def damp (r : ℝ) (a : Finset I → ℝ) (s : Finset I) := r^s.card * a s

variable [Fintype X] (φ : X → Cube I)

lemma dot_poly (f : X → ℝ) (d : ℕ) (a : Finset I → ℝ) :
    dot f (fun i => poly d a (φ i)) = ∑ s ∈ low I d, a s * coeff φ f s := by
  simp only [dot,poly,coeff,mul_sum,expect_sum_comm,mul_expect]
  exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

namespace UniformTo
variable [Nonempty X] {φ : X → Cube I} {d t : ℕ} (h : UniformTo φ t)
    (hd : 2*d ≤ t)
include h hd

lemma coeff_poly (a : Finset I → ℝ) {s : Finset I} (hs : s ∈ low I d) :
    coeff φ (fun i => poly d a (φ i)) s = a s := by
  rw [coeff,dot_comm,dot_poly]
  have he : ∀ u ∈ low I d, coeff φ (fun i => chi s (φ i)) u = if s = u then 1 else 0 := by
    intro u hu
    exact h.orth _ _ (by rw [mem_low] at hs hu; omega)
  simp only [sum_congr rfl (fun u hu => congrArg (a u * ·) (he u hu))]
  simp [hs]

lemma inner_poly (a b : Finset I → ℝ) :
    dot (fun i => poly d a (φ i)) (fun i => poly d b (φ i)) =
      ∑ s ∈ low I d, b s * a s := by
  rw [dot_poly]
  exact sum_congr rfl fun s hs => by rw [h.coeff_poly hd a hs]

lemma square_poly (a : Finset I → ℝ) :
    square (fun i => poly d a (φ i)) = ∑ s ∈ low I d, a s ^ 2 := by
  rw [← self_dot,h.inner_poly hd]
  simp only [sq]

lemma bessel (f : X → ℝ) : (∑ s ∈ low I d, coeff φ f s ^ 2) ≤ square f := by
  have hn := square_nonneg (fun i => f i - poly d (coeff φ f) (φ i))
  rw [square_sub f (fun i => poly d (coeff φ f) (φ i)),h.square_poly hd,dot_poly] at hn
  simp only [sq] at hn ⊢
  linarith

end UniformTo
end FixedHost.Rank
