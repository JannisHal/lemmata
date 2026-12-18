module

public import Lemmata.PerfectComm.Deterministic.Extension

@[expose] public section

/-! The numerical restriction on the coefficients holds for the actual
affine maps of the finite-dimensional extension. It includes the root
normalization and the readout coordinates. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.LP
open Finset Classical

variable {α : Type} [Fintype α] {Q : System α}

def unitVector (c : ↥(columns Q)) : Space Q := fun j => if j.val = c.val then 1 else 0

def Signed (v : ℝ) : Prop := v = -1 ∨ v = 0 ∨ v = 1

/-- The constant term and every coefficient in the standard basis
belong to {−1,0,1}. -/
def Ternary (f : Space Q →ᵃ[ℝ] ℝ) : Prop :=
  Signed (f 0) ∧ ∀ c : ↥(columns Q), Signed (f.linear (unitVector c))

theorem entry_unit (c : ↥(columns Q)) (j : Col α) :
    entry Q j (unitVector c) = if j = c.val then 1 else 0 := by
  by_cases h : j ∈ columns Q
  · rw [entry,dite_eq_left h]
    rfl
  · have ne : j ≠ c.val := fun eq => h (eq.symm ▸ c.property)
    simp [entry,h,ne]

theorem total_unit (c : ↥(columns Q)) (s : Finset (Col α)) :
    (∑ j ∈ s, entry Q j) (unitVector c) = if c.val ∈ s then 1 else 0 := by
  simp only [LinearMap.sum_apply,entry_unit,sum_ite_eq']

theorem signed_row (Q : System α) (r : Row α) :
    Ternary (rhs Q r - lhs Q r).toAffineMap := by
  constructor
  · exact Or.inr (Or.inl (map_zero (rhs Q r - lhs Q r)))
  · intro c
    simp only [LinearMap.toAffineMap_linear,LinearMap.sub_apply,rhs,lhs,total_unit]
    split <;> split <;> simp [Signed]

structure Coefficients (Q : System α) : Prop where
  equations : ∀ r, Ternary (equalities Q r)
  inequalities : ∀ r, Ternary (slacks Q r)
  projection : ∀ v : α, Ternary (entry Q (root (some v))).toAffineMap

theorem coefficients (Q : System α) : Coefficients Q := by
  refine ⟨?_,fun _ => signed_row _ _,?_⟩
  · rintro (_|r)
    · constructor
      · simp [equalities,Signed]
      · intro c
        simp only [equalities,AffineMap.sub_linear,LinearMap.toAffineMap_linear,
          AffineMap.const_linear,sub_zero,entry_unit]
        split <;> simp [Signed]
    · exact signed_row _ r.val
  · intro v
    refine ⟨Or.inr (Or.inl (map_zero (entry Q (root (some v))))),fun c => ?_⟩
    rw [LinearMap.toAffineMap_linear,entry_unit]
    split <;> simp [Signed]

end Lemmata.PerfectComm.StabGen.LP
