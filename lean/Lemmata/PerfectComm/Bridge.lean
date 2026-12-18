module

public import Lemmata.PerfectComm.Statement
public import Lemmata.PerfectComm.Extension

/-! Read the transcript lift as an extension in the sense of the core entry. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

variable {α : Type} [DecidableEq α] {G : SimpleGraph α}

/-- The incidence vectors used for the coloring argument have the archive convention. -/
theorem hull_eq_stab (G : SimpleGraph α) : convexHull ℝ (points G) = stabPolytope G := by
  have h (S : Finset α) : inc S = fun v => if v ∈ S then (1 : ℝ) else 0 := by
    funext v
    by_cases hv : v ∈ S <;> simp [hv, inc, bit]
  unfold stabPolytope
  apply congrArg (convexHull ℝ)
  ext x
  simp only [points, Set.mem_ofPred_eq, h]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- The nontrivial direction of the clique description, with the archive's `stabPolytope`. -/
theorem mem_stab_of_cliques {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (pg : Perfect G) {x : α → ℝ} (pos : ∀ v, 0 ≤ x v)
    (cl : ∀ K : Finset α, G.IsClique (K : Set α) → ∑ v ∈ K, x v ≤ 1) :
    x ∈ stabPolytope G := by
  rw [← hull_eq_stab]
  exact pg.from_cliques pos cl

variable [Fintype α]

/-- The variables are `(x,z)`. Put each clique equation in the affine subspace,
use the sum type for the two groups of coordinate inequalities, and project to `x`. -/
theorem HasCliqueLift.xc_le {s : ℕ} (h : HasCliqueLift G s) : xc (stabPolytope G) ≤ s := by
  obtain ⟨I, inst, M, size, _, eq⟩ := h
  let C := {K : Finset α // G.IsClique (K : Set α)}
  let row : C → (α → ℝ) →ᵃ[ℝ] ℝ := fun K =>
    AffineMap.const ℝ _ 1 -
      (∑ v ∈ K.val, (LinearMap.proj v : (α → ℝ) →ₗ[ℝ] ℝ)).toAffineMap
  let T : Matrix C I ℝ := fun K i => M K.val i
  let L := zeroLocus (liftEq row T (fun _ => 0))
  let signs : α ⊕ I → ((α → ℝ) × (I → ℝ)) →ᵃ[ℝ] ℝ := Sum.elim
    (fun v => (coord v).comp AffineMap.fst) (fun i => (coord i).comp AffineMap.snd)
  have equations (x : α → ℝ) (z : I → ℝ) : (x,z) ∈ L ↔
      ∀ K : Finset α, G.IsClique (K : Set α) →
        (∑ v ∈ K, x v) + (∑ i, M K i * z i) = 1 := by
    have ev (K : C) : row K x = 1 - ∑ v ∈ K.val, x v := by simp [row]
    have eval (K : C) : liftEq row T (fun _ => 0) K (x, z) =
        1 - (∑ v ∈ K.val, x v) - ∑ i, M K.val i * z i := by
      rw [liftEq_apply row T _ K x z, ev, add_zero]
    simp only [L, mem_zeroLocus, eval, sub_eq_zero]
    constructor
    · intro he K hk
      have e := he ⟨K, hk⟩
      change 1 - (∑ v ∈ K, x v) = ∑ i, M K i * z i at e
      linarith
    · intro he K
      have e := he K.val K.property
      linarith
  have ext : IsExtension (stabPolytope G) L signs AffineMap.fst := by
    rw [← hull_eq_stab, eq]
    ext x
    simp only [Set.mem_image, Prod.exists, mem_polyhedron, equations,
      Sum.forall, signs, Sum.elim_inl, Sum.elim_inr, AffineMap.coe_comp,
      Function.comp_apply, AffineMap.coe_fst, AffineMap.coe_snd, coord_apply,
      projection, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x', z, ⟨he, hx, hz⟩, rfl⟩
      exact ⟨hx, z, hz, he⟩
    · rintro ⟨hx, z, hz, he⟩
      exact ⟨x, z, ⟨he, hx, hz⟩, rfl⟩
  exact xc_le_iff.mpr (ext.hasExtension (by simpa only [Fintype.card_sum] using size))

end Lemmata.PerfectComm
