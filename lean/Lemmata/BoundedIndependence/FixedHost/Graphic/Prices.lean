module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Combined
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
It is enough to control prices on the legs of specified tours. Other
pairs can have arbitrarily large, nonlocal distances. The metric
applications use unnormalized input distances and divide by M only
inside the signed test.
-/
open Local
variable {I V : Type} [DecidableEq I] [Fintype I] [Fintype V] {k : ℕ} {M : ℝ}

abbrev Distance (V : Type) := V → V → ℝ

def twice (D : Distance V) (C : Circuit V) : ℝ :=
  ∑ a, ∑ b, D a b * C.w a b

def Selected (D : Cube I → Distance V) (C : Circuit V) (k : ℕ) (M : ℝ) : Prop :=
  ∀ a b, 0 < C.w a b →
    (∀ z, 0 ≤ D z a b ∧ D z a b ≤ M) ∧
    ∃ U : Finset I, U.card ≤ k ∧ Reads U (fun x => D x a b)

namespace Selected
variable {D : Cube I → Distance V} {C : Circuit V}

omit [DecidableEq I] [Fintype I] in
lemma max_total (h : Selected D C k M) (x : Cube I) :
    twice (D x) C ≤ M*(2*Fintype.card V) := by
  have hw : (∑ a, ∑ b, (C.w a b : ℝ)) = 2*Fintype.card V := by
    simp only [← Nat.cast_sum,C.full,sum_const,card_univ,smul_eq_mul]
    push_cast
    ring
  rw [← hw,mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  by_cases hw : 0 < C.w a b
  · exact mul_le_mul_of_nonneg_right ((h _ _ hw).1 x).2 (by positivity)
  · simp [Nat.eq_zero_of_not_pos hw]

lemma edge (h : Selected D C k M) (hM : 0 < M) (a b : V) :
    Budget k (M*C.w a b) (fun x => D x a b * C.w a b) := by
  by_cases hw : 0 < C.w a b
  · obtain ⟨hb,U,hU,hr⟩ := h _ _ hw
    apply Budget.one _ hU (by positivity)
    · intro x z
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right ((hb z).2.trans (by linarith [(hb x).1]))
        (by positivity)
    · intro x z he
      exact congrArg (fun w : ℝ => w * C.w a b) (hr x z he)
  · have hh := Nat.eq_zero_of_not_pos hw
    apply Budget.one (U := ∅) _ (by simp) (by positivity)
    · simp [hh]
    · intro x z _
      simp [hh]

lemma total (h : Selected D C k M) (hM : 0 < M) :
    Budget k (M*(2*Fintype.card V)) (fun x => twice (D x) C) := by
  have hw : (∑ a, ∑ b, M*(C.w a b : ℝ)) = M*(2*Fintype.card V) := by
    simp only [← mul_sum,← Nat.cast_sum,C.full,sum_const,card_univ,smul_eq_mul]
    push_cast
    ring
  rw [← hw]
  exact Budget.add univ _ _ fun a _ =>
    Budget.add univ (fun b x => D x a b * C.w a b) _ fun b _ => h.edge hM a b

end Selected

variable {D : Cube I → Distance V} {C : Circuit V} {β γ : ℝ}

def extend (D : Cube I → Distance V) (M β : ℝ) (C : Circuit V) (x : Cube I) : ℝ :=
  (M*(2*Fintype.card V))⁻¹ * twice (D x) C - β/M

lemma Selected.budget (h : Selected D C k M) (hM : 0 < M) [Nonempty V] (β : ℝ) :
    Budget k 1 (extend D M β C) := by
  have hh := (h.total hM).unit (a := (M*(2*Fintype.card V))⁻¹) (b := β/M) (by positivity)
  rwa [inv_mul_cancel₀ (by positivity : M*(2*Fintype.card V) ≠ 0)] at hh

omit [DecidableEq I] [Fintype I] in
lemma Selected.one (h : Selected D C k M) (hM : 0 < M) [Nonempty V]
    (hβ : 0 ≤ β) (x : Cube I) : extend D M β C x ≤ 1 := by
  have he := (inv_mul_le_iff₀ (by positivity : 0 < M*(2*Fintype.card V))).mpr
    (by simpa using h.max_total x : twice (D x) C ≤ M*(2*Fintype.card V)*1)
  exact (sub_le_self _ (by positivity : 0 ≤ β/M)).trans he

omit [DecidableEq I] [Fintype I] in
lemma own (hM : 0 < M) [Nonempty V] {x : Cube I}
    (hh : twice (D x) C ≤ 2*Fintype.card V*γ) :
    extend D M β C x ≤ γ/M - β/M := by
  apply sub_le_sub _ le_rfl
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hh.trans (le_of_eq (by field_simp))

end FixedHost.Rank.Graphic
