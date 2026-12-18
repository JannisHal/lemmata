module

public import Lemmata.PerfectComm.Deterministic.Projection

@[expose] public section

/-! Interpretation of the emitted rows as a finite-dimensional
extension in the archive's ExtendedFormulations interface. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.LP
open Finset Classical Lemmata.ExtendedFormulations
open Lemmata.PerfectComm (Perfect)
open Lemmata.XCLowerBounds (stabPolytope)

variable {α : Type} [Fintype α] {G : SimpleGraph α}
  {T : Tree α Unit} {m : ℕ}

def columns (Q : System α) : Finset (Col α) :=
  univ.image root ∪ Q.biUnion (fun r => r.2.1 ∪ r.2.2)

abbrev Space (Q : System α) := ↥(columns Q) → ℝ

def entry (Q : System α) (c : Col α) : Space Q →ₗ[ℝ] ℝ :=
  if h : c ∈ columns Q then LinearMap.proj ⟨c,h⟩ else 0

def extend (Q : System α) (z : Space Q) : Values α := fun c => entry Q c z

def lhs (Q : System α) (r : Row α) : Space Q →ₗ[ℝ] ℝ := ∑ c ∈ r.2.1, entry Q c
def rhs (Q : System α) (r : Row α) : Space Q →ₗ[ℝ] ℝ := ∑ c ∈ r.2.2, entry Q c

def equalities (Q : System α) : Option ↥(equations Q) → Space Q →ᵃ[ℝ] ℝ
  | none => (entry Q (root none)).toAffineMap - AffineMap.const ℝ _ 1
  | some r => (rhs Q r.val - lhs Q r.val).toAffineMap

def slacks (Q : System α) (r : ↥(inequalities Q)) : Space Q →ᵃ[ℝ] ℝ :=
  (rhs Q r.val - lhs Q r.val).toAffineMap

def readout (Q : System α) : Space Q →ᵃ[ℝ] (α → ℝ) :=
  (LinearMap.pi fun v => entry Q (root (some v))).toAffineMap

def embed (Q : System α) (z : Values α) : Space Q := fun c => z c.val

theorem on_column {Q : System α} {c : Col α} (z : Values α) (h : c ∈ columns Q) :
    extend Q (embed Q z) c = z c := by simp [extend,entry,h,embed]

theorem root_column (Q : System α) (j : Option α) : root j ∈ columns Q :=
  mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ _)))

theorem embed_solves {Q : System α} {z : Values α} (h : Solves Q z) :
    Solves Q (extend Q (embed Q z)) := by
  intro r hr
  have eq (S : Finset (Col α)) (sub : S ⊆ r.2.1 ∪ r.2.2) :
      ∑ c ∈ S, extend Q (embed Q z) c = ∑ c ∈ S, z c :=
    sum_congr rfl fun c hc => on_column z (mem_union.mpr
      (.inr (mem_biUnion.mpr ⟨r,hr,sub hc⟩)))
  rw [Holds,eq _ subset_union_left,eq _ subset_union_right]
  exact h r hr

theorem slack_eval (Q : System α) (r : Row α) (z : Space Q) :
    (rhs Q r - lhs Q r).toAffineMap z =
      (∑ c ∈ r.2.2, extend Q z c) - ∑ c ∈ r.2.1, extend Q z c := by
  simp [rhs,lhs,extend,LinearMap.sum_apply]

theorem feasible (Q : System α) (z : Space Q) :
    z ∈ polyhedron (zeroLocus (equalities Q)) (slacks Q) ↔
      Solves Q (extend Q z) ∧ extend Q z (root none) = 1 := by
  rw [mem_polyhedron,mem_zeroLocus]
  have scale : equalities Q none z = 0 ↔ extend Q z (root none) = 1 := by
    change entry Q (root none) z - 1 = 0 ↔ _
    exact sub_eq_zero
  constructor
  · rintro ⟨eq,le⟩
    refine ⟨?_,scale.mp (eq none)⟩
    intro r hr
    unfold Holds
    split
    next t =>
      have e := eq (some ⟨r,mem_filter.mpr ⟨hr,t⟩⟩)
      rw [equalities,slack_eval,sub_eq_zero] at e
      exact e.symm
    next f =>
      have e := le ⟨r,mem_filter.mpr ⟨hr,by simpa using f⟩⟩
      rw [slacks,slack_eval,sub_nonneg] at e
      exact e
  · rintro ⟨sol,one⟩
    constructor
    · rintro (_ | ⟨r,hr⟩)
      · exact scale.mpr one
      · obtain ⟨h,t⟩ := mem_filter.mp hr
        rw [equalities,slack_eval,sub_eq_zero]
        exact Eq.symm (by simpa only [Holds,t,↓reduceIte] using sol r h)
    · rintro ⟨r,hr⟩
      obtain ⟨h,t⟩ := mem_filter.mp hr
      rw [slacks,slack_eval,sub_nonneg]
      simpa only [Holds,t,Bool.false_eq_true,↓reduceIte] using sol r h

theorem interpretation (Q : System α) :
    IsExtension (projection Q) (zeroLocus (equalities Q)) (slacks Q) (readout Q) := by
  ext x
  constructor
  · rintro ⟨z,h,rfl⟩
    obtain ⟨sol,scale⟩ := (feasible Q z).mp h
    exact ⟨extend Q z,sol,scale,fun _ => rfl⟩
  · rintro ⟨z,h,unit,val⟩
    refine ⟨embed Q z,(feasible Q _).mpr ⟨embed_solves h,?_⟩,?_⟩
    · exact (on_column z (root_column Q none)).trans unit
    · funext v
      exact (on_column z (root_column Q (some v))).trans (val v)

theorem exact_extension (pg : Perfect G) (h : Checked G univ m T (Finish.End G)) :
    let Q := compile T
    IsExtension (stabPolytope G) (zeroLocus (equalities Q)) (slacks Q) (readout Q) := by
  rw [← exact_projection pg h]
  exact interpretation _

end Lemmata.PerfectComm.StabGen.LP
