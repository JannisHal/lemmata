module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Slots

/-! Three formulations of the finite compiler problem. All three expose the
same rank budget for multiplier and residual. `fixed` requires a common
mass for every test, a common envelope for every feature, or literally the
same quadratic left side in every slot, respectively. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
open Quadratic
variable {X Y V J : Type} {p n q b : ℕ}

/-- When `scalar` is true the same positive multiplier is required on every
entry. It may still depend on the dimension. -/
def Represents (S G : X → Y → ℝ) (scalar : Bool) (b : ℕ) := ∃ P R : X → Y → ℝ,
  RankLE P b ∧ RankLE R b ∧ (scalar → ∃ a : ℝ, 0 < a ∧ ∀ x y, P x y = a) ∧
  ∀ x y, S x y = P x y * G x y + R x y

lemma Represents.weaken {S G : X → Y → ℝ} {scalar : Bool} {a : ℕ}
    (h : Represents S G scalar a) (ha : a ≤ b) : Represents S G scalar b := by
  obtain ⟨P,R,hp,hr,he⟩ := h; exact ⟨P,R,hp.mono ha,hr.mono ha,he⟩

lemma Represents.transfer {S : X → Y → ℝ} {scalar : Bool} {a : ℕ}
    {T : X → V → ℝ} {E : Y → V} (h : Represents S (fun x y => T x (E y)) scalar b)
    (ht : RankLE T a) : RankLE S (b*a+b) := by
  obtain ⟨P,R,hp,hr,_,he⟩ := h
  rw [funext fun x => funext (he x)]
  exact (hp.mul (ht.restrict id E)).add hr

/-- A nonnegative mixture of the dictionary tests and their complements.
Zero weights allow arbitrary row-dependent scopes. -/
structure Mixture (X : Type) (n p q : ℕ) where
  test : Fin p → LocalTest 0 n q
  weight : X → Fin p → Bool → ℝ
  nonneg : ∀ x j a, 0 ≤ weight x j a
  unit : ∀ x, (∑ j, (weight x j true + weight x j false)) = 1
  cut : X → ℝ
  valid : ∀ x, 0 ≤ cut x ∧ cut x ≤ 1

namespace Mixture
variable (D : Mixture X n p q)

def mass (x : X) (j : Fin p) := D.weight x j true + D.weight x j false

def result (w : Cube n) : Cube p := fun j => !((D.test j).reject (zeroWord 0) w)

def failure (x : X) (w : Cube n) := ∑ j, ∑ a, D.weight x j a * val (a ^^ D.result w j)

def form (x : X) : Form p where
  b := 1/2-D.cut x
  a j := (D.weight x j true - D.weight x j false)/2
  A j := D.mass x j / 2
  dominates := by
    intro j; unfold mass; apply abs_le.mpr
    constructor <;> linarith [D.nonneg x j true,D.nonneg x j false]
  norm := by
    rw [← sum_div,show (∑ j, D.mass x j) = 1 from D.unit x]
    have he := abs_le.mpr (show -(1/2:ℝ) ≤ 1/2-D.cut x ∧ 1/2-D.cut x ≤ 1/2 by
      constructor <;> linarith [D.valid x]); linarith

lemma identity (x : X) (w : Cube n) : (D.form x).value (D.result w) = D.failure x w-D.cut x := by
  have he (j) : (∑ a, D.weight x j a * val (a ^^ D.result w j)) = D.mass x j/2 +
      (D.form x).a j * bit (D.result w j) := by
    cases D.result w j <;> simp [form,mass,bit,val] <;> ring
  rw [failure]; simp only [he,sum_add_distrib,← sum_div,show (∑ j, D.mass x j) = 1 from D.unit x]
  unfold Form.value affine; change 1/2-D.cut x+_ = _; ring
end Mixture

def average [Fintype J] (T : J → Equation V) (w : V → Bool) :=
  (∑ j, loss w (T j))/(Fintype.card J:ℝ)

def LocalCosts (S : X → Y → ℝ) (fixed scalar : Bool) (q b : ℕ) (g : ℝ) :=
  ∃ (n p : ℕ) (D : Mixture X n p q) (E : Y → Cube n), n ≤ b ∧ p ≤ b ∧
    (fixed → ∀ x y, D.mass x = D.mass y) ∧
    (∀ x w, g ≤ D.failure x w - D.cut x) ∧ Represents S (fun x y => D.failure x (E y)-D.cut x) scalar b

def Features (S : X → Y → ℝ) (fixed scalar : Bool) (b : ℕ) (g : ℝ) :=
  ∃ (p : ℕ) (C : Cover p) (F : X → Form p) (s : Y → Cube p), C.Small b ∧
    (fixed → ∀ x y, (F x).A = (F y).A) ∧ (∀ y, C.accepts (s y)) ∧
    (∀ x v, C.accepts v → g ≤ (F x).value v) ∧ Represents S (fun x y => (F x).value (s y)) scalar b

def Unweighted (S : X → Y → ℝ) (fixed scalar : Bool) (b : ℕ) (g c : ℝ) :=
  ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (_ : Nonempty V) (_ : Nonempty J)
    (T : X → J → Equation V) (E : Y → V → Bool), Fintype.card V ≤ b ∧ Fintype.card J ≤ b ∧
    0 ≤ c ∧ c ≤ 1 ∧
    (fixed → ∀ x y j, (T x j).1 = (T y j).1 ∧
      ((T x j).2 ≠ (T y j).2 → ∃ t, (T x j).1 = .unary t)) ∧
    (∀ x w, g ≤ average (T x) w - c) ∧ Represents S (fun x y => average (T x) (E y)-c) scalar b
end LPPCP.Frontier
