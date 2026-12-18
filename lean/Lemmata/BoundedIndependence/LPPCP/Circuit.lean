module

public import Lemmata.BoundedIndependence.LPPCP.Coset
public import Mathlib.Tactic.DeriveFintype

/-! A constant-size verifier test compiled into private NAND gates. Each gate equation
is `w + u*v = 1` over F₂. The final output test is unary. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {M p K R : ℕ}

/-- The gate at position `i` may inspect only the word, the proof or earlier gates. -/
inductive Wire (M p i : ℕ) where
  | input (j : Fin M)
  | proof (j : Fin p)
  | gate (j : Fin i)

def Wire.read {i : ℕ} (w : Wire M p i) (z : Cube M) (π : Cube p) (tr : Cube i) : Bool :=
  match w with
  | .input j => z j
  | .proof j => π j
  | .gate j => tr j

structure Circuit (M p K : ℕ) where
  left : (i : Fin K) → Wire M p i.val
  right : (i : Fin K) → Wire M p i.val
  out : Fin K

namespace Circuit
variable (C : Circuit M p K) (z : Cube M) (π : Cube p)

def next (i : Fin K) (tr : Cube i.val) : Bool :=
  !((C.left i).read z π tr && (C.right i).read z π tr)

def trace (i : Fin K) : Bool :=
  C.next z π i (fun j => trace ⟨j.val, j.isLt.trans i.isLt⟩)
termination_by i.val
decreasing_by exact j.isLt

def reject : Bool := !(C.trace z π C.out)

/-- `none` is the output test. `some i` is a single ternary quadratic equation. -/
def fail (tr : Cube K) : Option (Fin K) → Bool
  | none => !(tr C.out)
  | some i => tr i ^^ C.next z π i (fun j => tr ⟨j.val, j.isLt.trans i.isLt⟩)

def count (tr : Cube K) : ℝ := ∑ i, val (C.fail z π tr i)

lemma trace_unique (tr : Cube K) (h : ∀ i, C.fail z π tr (some i) = false) : tr = C.trace z π := by
  funext i
  induction i using WellFounded.induction (measure (fun i : Fin K => i.val)).wf with
  | h i ih =>
    rw [trace]
    have he : (fun j : Fin i.val => tr ⟨j.val, j.isLt.trans i.isLt⟩) =
        fun j => C.trace z π ⟨j.val, j.isLt.trans i.isLt⟩ := by
      funext j; exact ih _ j.isLt
    rw [← he]
    have hi := h i
    simp only [fail] at hi
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ hi

lemma honest : C.count z π (C.trace z π) = val (C.reject z π) := by
  have h (i : Fin K) : C.fail z π (C.trace z π) (some i) = false := by
    rw [fail, trace, Bool.xor_self]
  rw [count, Fintype.sum_option]; simp only [h, show val false = 0 from rfl, sum_const_zero, add_zero]; rfl

lemma sound (tr : Cube K) : val (C.reject z π) ≤ C.count z π tr := by
  by_cases h : ∀ i, C.fail z π tr (some i) = false
  · rw [C.trace_unique z π tr h, honest]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have he : C.fail z π tr (some i) = true := by simpa using hi
    apply le_trans (val_le _)
    have h₁ := single_le_sum (f := fun j => val (C.fail z π tr j))
      (fun j _ => val_nn _) (mem_univ (some i))
    rw [he] at h₁; exact h₁
end Circuit

/-- Variables and private traces in the final, unweighted quadratic instance. -/
structure Assignment (M p K R : ℕ) where
  z : Cube M
  proof : Cube p
  tr : Fin R → Cube K
  deriving Fintype

abbrev Tests (M p K R : ℕ) := Fin R → Circuit M p K

/-- Integer multiplicities `a,d` implement comparison probability `a/(a+d)`.
Tapes and coordinates are crossed so every test has the same number of copies. -/
abbrev Checks (M K R a d : ℕ) :=
  (Fin a ⊕ Fin d) × Fin M × Fin R × Option (Fin K)

variable {a d : ℕ}

def failure (C : Tests M p K R) (b : Cube M) (w : Assignment M p K R) : Checks M K R a d → Bool
  | (.inl _, i, _, none) => b i ^^ w.z i
  | (.inl _, _, _, some _) => false
  | (.inr _, _, r, j) => (C r).fail w.z w.proof (w.tr r) j

def violation (a d : ℕ) (C : Tests M p K R) (b : Cube M) (w : Assignment M p K R) :=
  (∑ j : Checks M K R a d, val (failure C b w j)) / (Fintype.card (Checks M K R a d) : ℝ)

def rejection (C : Tests M p K R) (z : Cube M) (π : Cube p) : ℝ :=
  (∑ r, val ((C r).reject z π)) / R

def honest (C : Tests M p K R) (z : Cube M) (π : Cube p) : Assignment M p K R :=
  ⟨z,π,fun r => (C r).trace z π⟩

def mix (a d : ℕ) : ℝ := a / ((a:ℝ)+d)

lemma checks_card (M K R a d : ℕ) : Fintype.card (Checks M K R a d) = (a+d)*M*R*(K+1) := by
  simp [Checks, Nat.mul_assoc]

lemma violation_eq (ha : 0 < a) (hM : 0 < M) (hR : 0 < R) (C : Tests M p K R)
    (b : Cube M) (w : Assignment M p K R) :
    violation a d C b w = (mix a d * (dist b w.z / M) + (1-mix a d) *
      ((∑ r, (C r).count w.z w.proof (w.tr r)) / R)) / (K+1:ℝ) := by
  have h₁ (i : Fin M) (r : Fin R) (j : Fin a) :
      (∑ k : Option (Fin K), val (failure (d := d) C b w (.inl j, i, r, k))) =
        val (b i ^^ w.z i) := by
    rw [Fintype.sum_option]; simp [failure, show val false = 0 from rfl]
  have h₂ (i : Fin M) (r : Fin R) (j : Fin d) :
      (∑ k : Option (Fin K), val (failure (a := a) C b w (.inr j, i, r, k))) =
        (C r).count w.z w.proof (w.tr r) := rfl
  rw [violation, checks_card]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, h₁, h₂, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, dist, mix]
  push_cast
  have : (0:ℝ) < a + d := by positivity
  field_simp; ring

lemma violation_honest (ha : 0 < a) (hM : 0 < M) (hR : 0 < R) (C : Tests M p K R)
    (b z : Cube M) (π : Cube p) :
    violation a d C b (honest C z π) =
      (mix a d * (dist b z / M) + (1-mix a d) * rejection C z π) / (K+1:ℝ) := by
  rw [violation_eq ha hM hR]; simp only [honest, Circuit.honest, rejection]

lemma violation_sound (ha : 0 < a) (hM : 0 < M) (hR : 0 < R) (C : Tests M p K R)
    (b : Cube M) (w : Assignment M p K R) :
    (mix a d * (dist b w.z / M) + (1-mix a d) * rejection C w.z w.proof) / (K+1:ℝ) ≤
      violation a d C b w := by
  have hω : mix a d ≤ 1 := (div_le_one (by positivity : (0:ℝ) < a+d)).mpr (by simp)
  rw [violation_eq ha hM hR, rejection]
  gcongr
  exact Circuit.sound ..
end LPPCP
