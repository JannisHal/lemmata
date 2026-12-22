module

public import Lemmata.TspBounds.Bounds.Visit

/-! From the selected tours in the two constructions to the archive's
optimization problem. Use an arbitrary affine subspace for the free equations
and an arbitrary real vector space for the variables. Neither the points nor
the subspace depend on the input. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Listed
open Lemmata.ExtendedFormulations Lemmata.BoundedIndependence
open FixedHost FixedHost.Rank FixedHost.Rank.PSD Finset TspCount

variable {N : ℕ} {I W X Y E : Type} {a c α : ℝ} {D : I → Fin N → Fin N → ℝ}

/-- The same optimization formulation as `Requires`, even when the real
variable space is not assumed to be finite dimensional. -/
def SizeBound (D : I → Fin N → Fin N → ℝ) (c a : ℝ) : Prop :=
  ∀ α : ℝ, 1 ≤ α → α ≤ a →
    let val := fun i => cost (D i)
    let opt := fun i => optimum (D i)
    let target := fun i => opt i / α
    ∀ (r : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] (L : AffineSubspace ℝ E),
      (∀ (s : Fin r → E →ᵃ[ℝ] ℝ) p w,
        IsLPFormulationOf (-1) val target opt L s p w → Real.exp (c*N) ≤ r) ∧
      (∀ (G : E →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) p w,
        IsSDPFormulationOf (-1) val target opt L G p w → Real.exp (c*N) ≤ r)

theorem SizeBound.requires (h : SizeBound D c a) : Requires D c a := by
  intro α ha hb
  constructor
  · refine le_iInf₂ fun r ⟨d,L,s,p,w,hf⟩ => ?_
    exact ENat.natCast_le_natCast.mpr (Nat.ceil_le.mpr ((h α ha hb r _ L).1 s p w hf))
  · refine le_iInf₂ fun r ⟨d,L,G,p,w,hf⟩ => ?_
    exact ENat.natCast_le_natCast.mpr (Nat.ceil_le.mpr ((h α ha hb r _ L).2 G p w hf))

variable [AddCommGroup E] [Module ℝ E]

private def form (L : AffineSubspace ℝ E) (x : E) (f : E →ᵃ[ℝ] ℝ) :
    Form L.direction := ⟨f.linear.comp L.direction.subtype, f x⟩

private lemma form_eval (L : AffineSubspace ℝ E) (x : E) (f : E →ᵃ[ℝ] ℝ)
    (v : L.direction) : (form L x f).atPt v = f (v.val +ᵥ x) :=
  (f.map_vadd x v.val).symm

private lemma sound (i : I) : IsSoundInstance (-1) (fun j => cost (D j))
    (fun j => optimum (D j)) i := by
  intro π
  simp only [neg_one_mul,neg_le_neg_iff]
  exact inf'_le (cost (D i)) (mem_univ π)

variable [Fintype W] {M : X → W → W → ℝ} {T : Y → Tour W}
  (e : Fin N ≃ W) (f : X → I) (eq : ∀ i u v, D (f i) u v = M i (e u) (e v))

include eq in
/-- Translate by one encoded order. Only selected orders need to be
represented, but the soundness comparison uses an actual optimum tour. -/
private def eliminate (hN : 2 ≤ N) (ha : 1 ≤ α) (L : AffineSubspace ℝ E)
    (ok : E → Prop) (p : Equiv.Perm (Fin N) → E) (w : I → E →ᵃ[ℝ] ℝ)
    (hp : ∀ π, p π ∈ L ∧ ok (p π))
    (hw : ∀ i, (∀ π, w i (p π) = cost (D i) π) ∧
      ∀ x, x ∈ L ∧ ok x → -1 * w i x ≤ -1 * (optimum (D i) / α)) :
    TspCount.Represents M T α (fun v : L.direction => ok (v.val +ᵥ p 1)) := by
  choose π hπ using fun y => listing hN (rename e.symm (T y))
  let q (y) : L.direction :=
    ⟨p (π y) -ᵥ p 1, AffineSubspace.vsub_mem_direction (hp _).1 (hp _).1⟩
  have back (y) : (q y).val +ᵥ p 1 = p (π y) := vsub_vadd _ _
  refine ⟨q, fun i => form L (p 1) (w (f i)), ?_, ?_, ?_⟩
  · intro y
    rw [back]
    exact (hp _).2
  · intro i y
    rw [form_eval, back, (hw _).1, hπ, rename_cost]
    simp only [eq, e.apply_symm_apply]
  · intro i v hv
    have hb := (hw (f i)).2 (v.val +ᵥ p 1)
      ⟨AffineSubspace.vadd_mem_of_mem_direction v.property (hp 1).1, hv⟩
    simp only [neg_one_mul,neg_le_neg_iff] at hb
    obtain ⟨C,hC⟩ := attained (D (f i))
    refine ⟨rename e C,?_⟩
    rw [rename_cost, ← show D (f i) = _ from funext fun u => funext (eq i u), hC,
      form_eval, mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < α)).mp hb

include eq in
/-- A common model on any larger family restricts to the hard columns
without adding LP rows or increasing the order of the pencil. -/
theorem of_bound (hN : 2 ≤ N)
    (h : ∀ α : ℝ, 1 ≤ α → α ≤ a → TspCount.Lower M T α (Real.exp (c*N))) :
    SizeBound D c a := by
  intro α ha hb
  dsimp only
  intro r E _ _ L
  obtain ⟨hl,hs⟩ := h α ha hb L.direction (Fin r)
  constructor
  · rintro s p w ⟨hf,hw⟩
    let H := fun j => form L (p 1) (s j)
    have he (v : L.direction) : Feasible H v ↔ ∀ j, 0 ≤ s j (v.val +ᵥ p 1) := by
      simp only [Feasible, H, form_eval]
    rw [← Fintype.card_fin r]
    apply hl H
    rw [funext fun v => propext (he v)]
    exact eliminate e f eq hN ha L (fun x => ∀ j, 0 ≤ s j x) p w hf (fun i => hw i (sound i))
  · rintro G p w ⟨hf,hw⟩
    let A : Pencil L.direction (Fin r) := ⟨G.linear.comp L.direction.subtype, G (p 1)⟩
    have he (v : L.direction) : A.ok v ↔ (G (v.val +ᵥ p 1)).PosSemidef := by
      rw [G.map_vadd]; rfl
    rw [← Fintype.card_fin r]
    apply hs A
    rw [funext fun v => propext (he v)]
    exact eliminate e f eq hN ha L (fun x => (G x).PosSemidef) p w hf (fun i => hw i (sound i))

end Lemmata.TspBounds.Listed
