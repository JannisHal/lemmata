module

public import Lemmata.TspBounds.Weighted.Board

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A finite Walsh calculation on an affine fibre. Instead of invoking
duality for the two incidence maps, we test the joint characters under
all translations of their common input. -/
noncomputable section
namespace TspWeighted
open Finset FixedHost.Rank
variable {K I J : Type} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

def plus (x y : Cube K) : Cube K := fun k => x k ^^ y k
def ShiftLaw (f df : Cube K → Cube I) : Prop :=
  ∀ y δ, f (plus y δ) = plus (f y) (df δ)

def shiftBy (δ : Cube K) : Equiv.Perm (Cube K) where
  toFun x := plus x δ
  invFun x := plus x δ
  left_inv x := by ext; simp [plus]
  right_inv x := by ext; simp [plus]

variable {f df : Cube K → Cube I} {g dg : Cube K → Cube J}

omit [Fintype J] [DecidableEq J] in
lemma only_constant (hf : ShiftLaw f df) (hg : ShiftLaw g dg)
    (w : Finset I) (s : Finset J)
    (hn : (∑ y, chi w (f y) * chi s (g y)) ≠ 0) (δ : Cube K) :
    chi w (df δ) = chi s (dg δ) := by
  let F y := chi w (f y) * chi s (g y)
  have he (y) : F (shiftBy δ y) * chi w (df δ) = F y * chi s (dg δ) := by
    change F (plus y δ) * _ = _
    unfold F
    rw [hf,hg]; unfold plus; rw [chi_add,chi_add]
    linear_combination chi w (f y) * chi s (g y) * chi s (dg δ) * (chi_sq w (df δ))
  apply mul_left_cancel₀ hn
  change (∑ y, F y) * _ = (∑ y, F y) * _
  conv => lhs; rw [← Equiv.sum_comp (shiftBy δ) F]
  rw [sum_mul,sum_mul]
  exact sum_congr rfl fun y _ => he y

omit [DecidableEq J] in
lemma all_zero (x : Cube J) :
    (∏ j, (1 + sign (x j))) = if ∀ j, x j = false then 2^(Fintype.card J) else 0 := by
  split
  next h => norm_num [h,sign]
  next h =>
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp [sign,hj])

abbrev Fibre (g : Cube K → Cube J) := {y // ∀ j, g y j = false}

omit [DecidableEq J] in
lemma select (F : Cube K → ℝ) (g : Cube K → Cube J) :
    (∑ s ∈ (univ : Finset J).powerset, ∑ y, F y * chi s (g y)) =
      (∑ y : Fibre g, F y.val) * 2^(Fintype.card J) := by
  let A := univ.filter (fun y => ∀ j, g y j = false)
  have hh : ∑ y ∈ A, F y = ∑ y : Fibre g, F y.val :=
    sum_subtype _ (by simp [A]) _
  rw [sum_comm,← hh,sum_mul]
  simp only [chi,← mul_sum,← prod_one_add,all_zero,A,sum_filter,mul_ite,mul_zero]

omit [DecidableEq J] in
theorem conditional {t : ℕ} (hf : ShiftLaw f df) (hg : ShiftLaw g dg)
    (ht : ∀ (w : Finset I) (s : Finset J), w.card ≤ t →
      (∀ δ, chi w (df δ) = chi s (dg δ)) → w = ∅ ∧ s = ∅) :
    Nonempty (Fibre g) ∧ UniformTo (fun y : Fibre g => f y.val) t := by
  have vanish (w : Finset I) (s : Finset J) (hw : w.card ≤ t) (hn : ¬ (w = ∅ ∧ s = ∅)) :
      ∑ y, chi w (f y) * chi s (g y) = 0 := by
    by_contra he
    exact hn (ht w s hw (only_constant hf hg _ _ he))
  constructor
  · have hh := select (fun y => chi ∅ (f y)) g
    rw [sum_eq_single ∅] at hh
    · by_contra h
      have : IsEmpty (Fibre g) := not_nonempty_iff.mp h
      simp at hh
    · intro s _ hs
      exact vanish _ _ (by simp) (by simp [hs])
    · simp
  · intro w hw hd
    have hh := select (fun y => chi w (f y)) g
    rw [sum_eq_zero (fun s _ => vanish _ _ hd (by simp [hw]))] at hh
    rw [Fintype.expect_eq_sum_div_card,(mul_eq_zero.mp hh.symm).resolve_right (by positivity)]
    simp

end TspWeighted
