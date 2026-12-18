module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-! Finite real probability laws and the Walsh characters on bit strings. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped symmDiff
namespace LPPCP

structure Law (X : Type) [Fintype X] where
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1

namespace Law
variable {X Y : Type} [Fintype X] [Fintype Y] (μ : Law X)

def avg (f : X → ℝ) : ℝ := ∑ x, μ.w x * f x

def uniform (X : Type) [Fintype X] [Nonempty X] : Law X where
  w _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  mass := by simp [nsmul_eq_mul, Fintype.card_ne_zero]

@[simp] lemma const (c : ℝ) : μ.avg (fun _ => c) = c := by
  simp [avg, ← sum_mul, μ.mass]

lemma congr {f g : X → ℝ} (h : ∀ x, f x = g x) : μ.avg f = μ.avg g := by rw [funext h]

lemma mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

lemma pos {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.avg f := by
  simpa using μ.mono (f := fun _ => 0) h

lemma bound {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : μ.avg f ≤ c := by
  simpa using μ.mono (g := fun _ => c) h

lemma add (f g : X → ℝ) : μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp [avg, mul_add, sum_add_distrib]

lemma sub (f g : X → ℝ) : μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma smul (c : ℝ) (f : X → ℝ) : μ.avg (fun x => c * f x) = c * μ.avg f := by
  simp [avg, mul_sum, mul_left_comm]

lemma mul (c : ℝ) (f : X → ℝ) : μ.avg (fun x => f x * c) = μ.avg f * c := by
  simp [avg, sum_mul, mul_assoc]

lemma sum {ι : Type} (s : Finset ι) (f : X → ι → ℝ) :
    μ.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, μ.avg fun x => f x i := by
  simp only [avg, mul_sum]; exact sum_comm

lemma cs (f g : X → ℝ) :
    μ.avg (fun x => f x * g x) ^ 2 ≤ μ.avg (fun x => f x ^ 2) * μ.avg (fun x => g x ^ 2) := by
  let a := μ.avg fun x => f x ^ 2
  let b := μ.avg fun x => g x ^ 2
  let c := μ.avg fun x => f x * g x
  have h (u v : ℝ) : 0 ≤ u^2 * a + v^2 * b - (2*u*v)*c := by
    unfold a b c
    rw [← μ.smul, ← μ.smul, ← μ.smul, ← μ.add, ← μ.sub]
    exact μ.pos fun x => by nlinarith [sq_nonneg (u * f x - v * g x)]
  change c^2 ≤ a * b
  have ha : 0 ≤ a := μ.pos fun _ => sq_nonneg _
  rcases ha.eq_or_lt with he|hp
  · have H : c = 0 := by
      by_contra hn
      have hc := sq_pos_of_ne_zero hn
      have h₁ := h (b+1) (2*c)
      rw [← he] at h₁
      nlinarith
    simp [H, ← he]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [h c a]

lemma cs_bound (f g : X → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : μ.avg (fun x => f x ^ 2) ≤ a ^ 2)
    (hg : μ.avg (fun x => g x ^ 2) ≤ b ^ 2) :
    μ.avg (fun x => f x * g x) ≤ a * b := by
  have he := (μ.cs f g).trans (mul_le_mul hf hg (μ.pos fun _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at he
  nlinarith [mul_nonneg ha hb]

end Law

abbrev Cube (m : ℕ) := Fin m → Bool
abbrev Mask (m : ℕ) := Finset (Fin m)
variable {m : ℕ}

def U (m : ℕ) := Law.uniform (Cube m)

def bit (b : Bool) : ℝ := if b then -1 else 1

def chi (S : Mask m) (x : Cube m) : ℝ := ∏ i ∈ S, bit (x i)

def flip (i : Fin m) (x : Cube m) : Cube m := fun j => if j = i then !(x j) else x j

@[simp] lemma bit_sq (b : Bool) : bit b ^ 2 = 1 := by cases b <;> norm_num [bit]
@[simp] lemma bit_not (b : Bool) : bit (!b) = -bit b := by cases b <;> norm_num [bit]
@[simp] lemma bit_xor (b c : Bool) : bit (b ^^ c) = bit b * bit c := by
  cases b <;> cases c <;> norm_num [bit]
@[simp] lemma chi_empty (x : Cube m) : chi ∅ x = 1 := by simp [chi]
@[simp] lemma chi_single (i : Fin m) (x : Cube m) : chi {i} x = bit (x i) := by simp [chi]
@[simp] lemma flip_flip (i : Fin m) (x : Cube m) : flip i (flip i x) = x := by
  funext j; by_cases h : j = i <;> simp [flip, h]

lemma chi_flip (i : Fin m) (x : Cube m) (S : Mask m) :
    chi S (flip i x) = if i ∈ S then -chi S x else chi S x := by
  have he : (∏ j ∈ S.erase i, bit (flip i x j)) = ∏ j ∈ S.erase i, bit (x j) := by
    apply prod_congr rfl; intro j hj; simp [flip, (mem_erase.mp hj).1]
  unfold chi
  split
  next hi => rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun j => bit (x j)) hi, he]; simp [flip]
  next hi => rwa [erase_eq_of_notMem hi] at he

lemma chi_mul (S T : Mask m) (x : Cube m) : chi S x * chi T x = chi (S ∆ T) x := by
  have hx (A : Mask m) : chi A x = ∏ i, if i ∈ A then bit (x i) else 1 := by
    rw [prod_ite_mem, univ_inter]; rfl
  rw [hx, hx, hx, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [a, b, mem_symmDiff, ← pow_two]

lemma sd_card (S T : Mask m) : (S ∆ T).card ≤ S.card + T.card := by
  apply le_trans _ (card_union_le S T)
  apply card_le_card
  intro i hi
  rw [mem_symmDiff] at hi
  exact mem_union.mpr (hi.imp And.left And.left)

lemma U_flip (i : Fin m) (f : Cube m → ℝ) :
    (U m).avg (fun x => f (flip i x)) = (U m).avg f := by
  unfold U Law.avg Law.uniform
  exact Fintype.sum_equiv ⟨flip i, flip i, flip_flip i, flip_flip i⟩ _ _ (fun _ => rfl)

lemma U_chi (S : Mask m) (hne : S ≠ ∅) : (U m).avg (chi S) = 0 := by
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
  have e := U_flip i (chi S)
  simp_rw [chi_flip, ite_eq_left hi, ← neg_one_mul (chi S _), Law.smul] at e
  linarith

/-- The nonconstant parity moments characterize t-wise uniformity. `word` may repeat words. -/
def UniformTo {X : Type} [Fintype X] (μ : Law X) (word : X → Cube m) (t : ℕ) : Prop :=
  ∀ S : Mask m, S.card ≤ t → S ≠ ∅ → μ.avg (fun x => chi S (word x)) = 0

lemma uniform_full (m t : ℕ) : UniformTo (U m) id t := fun S _ hn => U_chi S hn

lemma UniformTo.orth {X : Type} [Fintype X] {μ : Law X} {w : X → Cube m} {t : ℕ}
    (h : UniformTo μ w t) (S T : Mask m) (hST : S.card + T.card ≤ t) :
    μ.avg (fun x => chi S (w x) * chi T (w x)) = if S = T then 1 else 0 := by
  simp_rw [chi_mul]
  split
  next he => simp [he]
  next he => exact h _ ((sd_card S T).trans hST) (mt symmDiff_eq_empty.mp he)

end LPPCP
