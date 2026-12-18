module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Extension
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Add exactly one coordinate for the affine constant. -/
variable {Y R : Type} [Fintype Y] [Fintype R]

def augment (M : Mat R) (t : ℝ) : Mat (Option R) :=
  Matrix.of fun i j => match i,j with
  | none,none => t
  | some i,some j => M i j
  | _,_ => 0

lemma quad_augment (M : Mat R) (t : ℝ) (v : Vec (Option R)) :
    quad (augment M t) v = t * v none ^ 2 + quad M (fun i => v (some i)) := by
  simp [quad,mulVec,dotProduct,Fintype.sum_option,augment]
  ring

lemma augment_pos {M : Mat R} {t : ℝ} (hm : M.PosSemidef) (ht : 0 ≤ t) :
    (augment M t).PosSemidef := by
  refine psd_intro (IsHermitian.ext fun i j => ?_) (fun v => ?_)
  · cases i <;> cases j <;> simp only [augment,of_apply,star_trivial]
    simpa using hm.isHermitian.apply _ _
  rw [quad_augment]
  exact add_nonneg (mul_nonneg ht (sq_nonneg _)) (quad_nn hm _)

omit [Fintype R] in
lemma of_augment_pos {M : Mat R} {t : ℝ} (h : (augment M t).PosSemidef) :
    M.PosSemidef ∧ 0 ≤ t := by
  exact ⟨h.submatrix some,h.diag_nonneg (i := none)⟩

omit [Fintype R] in
lemma mix_augment (C : Y → Mat R) (a : Y → ℝ) :
    mix (fun y => augment (C y) 1) a = augment (mix C a) (∑ y, a y) := by
  ext i j
  cases i <;> cases j <;> simp [mix_eq,Matrix.sum_apply,augment]

variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure Pencil (E R : Type) [AddCommGroup E] [Module ℝ E] where
  lin : E →ₗ[ℝ] Mat R
  base : Mat R

def Pencil.eval (P : Pencil E R) (v : E) := P.lin v + P.base

def Pencil.ok (P : Pencil E R) (v : E) := (P.eval v).PosSemidef

omit [Fintype R] in
lemma Pencil.mix_eval (P : Pencil E R) (p : Y → E) (a : Y → ℝ) :
    mix (fun y => P.eval (p y)) a = P.lin (∑ y, a y • p y) + (∑ y, a y) • P.base := by
  simp only [mix_eq,eval,smul_add,sum_add_distrib,map_sum,map_smul,sum_smul]

omit [Fintype R] in
lemma Pencil.scale_eval (P : Pencil E R) (t : ℝ) (ht : 0 < t) (v : E) :
    P.eval (t⁻¹ • v) = t⁻¹ • (P.lin v + t • P.base) := by
  rw [eval,map_smul,smul_add,inv_smul_smul₀ ht.ne']

omit [Fintype R] in
theorem valid_homogeneous {P : Pencil E R} {f : Form E} {p : E} (hp : P.ok p)
    (hv : ∀ u, P.ok u → 0 ≤ f.atPt u) {v : E} {t : ℝ} (ht : 0 ≤ t)
    (hu : (P.lin v + t • P.base).PosSemidef) :
    0 ≤ f.lin v + t * f.offset := by
  rcases ht.eq_or_lt with he|ht'
  · subst t
    simp only [zero_smul,zero_mul,add_zero] at hu ⊢
    by_contra! hneg
    let a := (f.atPt p + 1)/(-f.lin v)
    have ha : 0 ≤ a := div_nonneg (by linarith [hv p hp]) (by linarith)
    have hr : P.ok (p + a • v) := by
      have hh : P.eval (p + a • v) = P.eval p + a • P.lin v := by
        simp only [Pencil.eval,map_add,map_smul]
        abel
      rw [Pencil.ok,hh]
      exact PosSemidef.add hp (hu.smul ha)
    have hb := hv _ hr
    have hc : a * (-f.lin v) = f.atPt p + 1 := div_mul_cancel₀ _ (by linarith)
    simp only [Form.atPt,map_add,map_smul,smul_eq_mul] at hc hb
    linarith
  · have hh : P.ok (t⁻¹ • v) := by
      rw [Pencil.ok,P.scale_eval _ ht']
      exact hu.smul (inv_nonneg.mpr ht)
    have he : t * f.atPt (t⁻¹ • v) = f.lin v + t*f.offset := by
      rw [Form.atPt,map_smul,smul_eq_mul,mul_add,← mul_assoc,mul_inv_cancel₀ ht'.ne',one_mul]
    rw [← he]
    exact mul_nonneg ht (hv _ hh)

variable {X : Type} {M : X → Y → ℝ}

structure AffineSDP (M : X → Y → ℝ) (E R : Type) [AddCommGroup E] [Module ℝ E] where
  pencil : Pencil E R
  point : Y → E
  objective : X → Form E
  feasible : ∀ y, pencil.ok (point y)
  exact_on : ∀ x y, (objective x).atPt (point y) = M x y
  valid : ∀ x p, pencil.ok p → 0 ≤ (objective x).atPt p

namespace AffineSDP

variable (P : AffineSDP M E R)

def column (y : Y) := augment (P.pencil.eval (P.point y)) 1

omit [Fintype Y] in
lemma positive (y : Y) : (P.column y).PosSemidef := augment_pos (P.feasible y) zero_le_one

variable [Nonempty Y]

omit [Fintype R] in
lemma nonnegative (x : X) (a : Y → ℝ) (h : (mix P.column a).PosSemidef) :
    0 ≤ weighted (M x) a := by
  have he : M x = fun y => (P.objective x).atPt (P.point y) :=
    funext fun y => (P.exact_on x y).symm
  rw [he,weighted_form]
  unfold column at h
  rw [mix_augment,P.pencil.mix_eval] at h
  have hh := of_augment_pos h
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact valid_homogeneous (P.feasible y) (P.valid x) hh.2 hh.1

/-- An affine pencil of order r gives a PSD factorization of order
r+1. The proof uses no attainment or strict feasibility assumption. -/
def factor (P : AffineSDP M E R) : Factors M (Option R) := by
  classical
  choose T hT hh using fun x => extend_psd P.positive (weighted (M x)) (P.nonnegative x)
  refine {
    left := T
    right := P.column
    left_pos := hT
    right_pos := P.positive
    value := ?_
  }
  intro x y
  have he := hh x (Pi.single y 1)
  rwa [weighted_one,mix_one] at he

end AffineSDP

end FixedHost.Rank.PSD
