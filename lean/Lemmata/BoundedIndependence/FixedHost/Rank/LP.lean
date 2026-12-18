module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Extension
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset

/-!
An unrestricted affine LP, after parameterizing its affine equations.
The ambient real vector space is arbitrary and the points encoding the
columns need not depend linearly on combinatorial solutions.
-/
variable {E X Y R : Type} [AddCommGroup E] [Module ℝ E]

structure Form (E : Type) [AddCommGroup E] [Module ℝ E] where
  lin : E →ₗ[ℝ] ℝ
  offset : ℝ

def Form.atPt (f : Form E) (v : E) := f.lin v + f.offset

def Feasible (H : R → Form E) (v : E) : Prop := ∀ i, 0 ≤ (H i).atPt v

structure AffineLP (M : X → Y → ℝ) (E R : Type) [AddCommGroup E] [Module ℝ E] where
  H : R → Form E
  point : Y → E
  objective : X → Form E
  feasible : ∀ y, Feasible H (point y)
  exact_on : ∀ x y, (objective x).atPt (point y) = M x y
  valid : ∀ x p, Feasible H p → 0 ≤ (objective x).atPt p

/-- Homogenization, including the recession case with weight zero. -/
theorem valid_homogeneous {H : R → Form E} {f : Form E} {p : E} (hp : Feasible H p)
    (hv : ∀ u, Feasible H u → 0 ≤ f.atPt u) {u : E} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ i, 0 ≤ (H i).lin u + t * (H i).offset) :
    0 ≤ f.lin u + t * f.offset := by
  rcases ht.eq_or_lt with he|ht'
  · subst t
    simp only [zero_mul,add_zero] at hu ⊢
    by_contra! hneg
    let a := (f.atPt p + 1)/(-f.lin u)
    have ha : 0 ≤ a := div_nonneg (by linarith [hv p hp]) (by linarith)
    have hr : Feasible H (p + a • u) := by
      intro i
      have hh := hp i
      simp only [Form.atPt,map_add,map_smul,smul_eq_mul] at hh ⊢
      linarith [mul_nonneg ha (hu i)]
    have hb := hv _ hr
    have hc : a * (-f.lin u) = f.atPt p + 1 :=
      div_mul_cancel₀ _ (by linarith)
    simp only [Form.atPt,map_add,map_smul,smul_eq_mul] at hc hb
    linarith
  · have he : ∀ g : Form E, t * g.atPt (t⁻¹ • u) = g.lin u + t*g.offset := by
      intro g
      rw [Form.atPt,map_smul,smul_eq_mul,mul_add,← mul_assoc,mul_inv_cancel₀ ht'.ne',one_mul]
    have hr : Feasible H (t⁻¹ • u) := by
      intro i
      apply nonneg_of_mul_nonneg_right _ ht'
      rw [he]
      exact hu i
    rw [← he]
    exact mul_nonneg ht (hv _ hr)

variable [Fintype Y]

def weighted (b : Y → ℝ) : (Y → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun a => ∑ y, a y * b y
  map_add' := by simp [add_mul,sum_add_distrib]
  map_smul' := by simp [mul_sum,mul_assoc]

lemma weighted_form (f : Form E) (p : Y → E) (a : Y → ℝ) :
    weighted (fun y => f.atPt (p y)) a =
      f.lin (∑ y, a y • p y) + (∑ y, a y) * f.offset := by
  simp [weighted,Form.atPt,map_sum,map_smul,mul_add,sum_add_distrib,sum_mul]

lemma weighted_one [DecidableEq Y] (b : Y → ℝ) (y : Y) :
    weighted b (Pi.single y 1) = b y := by
  simp [weighted,Pi.single_apply]

namespace AffineLP
variable {M : X → Y → ℝ} (P : AffineLP M E R)

/-- An inequality inactive on all selected columns can be replaced by
    a constant on their span. Add one coordinate for homogenization. -/
def column (r : Option R) (y : Y) : ℝ := by
  classical
  exact match r with
    | none => 1
    | some i => if ∀ z, (P.H i).atPt (P.point z) = 0 then 1 else (P.H i).atPt (P.point y)

lemma column_nn (r : Option R) (y : Y) : 0 ≤ P.column r y := by
  classical
  cases r with
  | none => exact zero_le_one
  | some i =>
    simp only [column]
    split
    · exact zero_le_one
    · exact P.feasible y i

def features : (Y → ℝ) →ₗ[ℝ] (Option R → ℝ) where
  toFun a i := weighted (P.column i) a
  map_add' := by intro x y; funext i; simp
  map_smul' := by intro c x; funext i; simp

variable [Nonempty Y]

lemma interior (i : Option R) : 0 < P.features (fun _ => 1) i := by
  classical
  change 0 < ∑ y, 1 * P.column i y
  refine sum_pos' (fun y _ => mul_nonneg zero_le_one (P.column_nn i y)) ?_
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  cases i with
  | none => exact ⟨y₀,mem_univ _,by simp [column]⟩
  | some i =>
    by_cases h : ∀ z, (P.H i).atPt (P.point z) = 0
    · exact ⟨y₀,mem_univ _,by simp [column,h]⟩
    · obtain ⟨y,hy⟩ := not_forall.mp h
      exact ⟨y,mem_univ _,by simpa [column,h] using lt_of_le_of_ne (P.feasible y i) (Ne.symm hy)⟩

lemma positive (x : X) (a : Y → ℝ) (h : ∀ r, 0 ≤ P.features a r) :
    0 ≤ weighted (M x) a := by
  classical
  have he : M x = fun y => (P.objective x).atPt (P.point y) :=
    funext fun y => (P.exact_on x y).symm
  rw [he,weighted_form]
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  refine valid_homogeneous (P.feasible y₀) (P.valid x) ?_ ?_
  · simpa [features,column,weighted] using (h none)
  · intro i
    rw [← weighted_form]
    by_cases hc : ∀ z, (P.H i).atPt (P.point z) = 0
    · simp [weighted,hc]
    · have hh : P.column (some i) = fun y => (P.H i).atPt (P.point y) :=
        funext fun _ => by simp [column,hc]
      rw [← hh]
      exact h (some i)

/-- The extra rank-one term accounts for the nonnegative constant. -/
def factor [Fintype R] (P : AffineLP M E R) : NNFactors M (Option R) := by
  classical
  choose w hw he using fun x => orthant_factor P.features (weighted (M x))
      (P.positive x) _ P.interior
  refine {
    left := fun r x => w x r
    right := P.column
    left_nn := fun r x => hw x r
    right_nn := P.column_nn
    value := ?_
  }
  intro x y
  have hh := he x (Pi.single y 1)
  simp only [features,LinearMap.coe_mk,AddHom.coe_mk,weighted_one] at hh
  exact hh

end AffineLP
end FixedHost.Rank
