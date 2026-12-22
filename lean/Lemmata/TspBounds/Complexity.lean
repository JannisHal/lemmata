module

public import Lemmata.TspBounds.Tours

/-! Passing from the archive's `fcLP` and `fcSDP` to circuit lower bounds.
Translate the affine subspace by one encoded order. The resulting LP rows
and the matrix pencil have exactly the original index type. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds
open Lemmata.ExtendedFormulations Lemmata.BoundedIndependence
open FixedHost FixedHost.Rank FixedHost.Rank.Graphic Finset

variable {N : ℕ} {I E R : Type} [AddCommGroup E] [Module ℝ E]
  {D : I → Distance (Fin N)} {α : ℝ}

private def translated (L : AffineSubspace ℝ E) (x : E) (f : E →ᵃ[ℝ] ℝ) :
    Form L.direction := ⟨f.linear.comp L.direction.subtype, f x⟩

private lemma at_translated (L : AffineSubspace ℝ E) (x : E) (f : E →ᵃ[ℝ] ℝ)
    (v : L.direction) : (translated L x f).atPt v = f (v.val +ᵥ x) :=
  (f.map_vadd x v.val).symm

private lemma sound (i : I) : IsSoundInstance (-1) (fun j => cost (D j))
    (fun j => optimum (D j)) i := by
  intro π
  simp only [neg_one_mul,neg_le_neg_iff]
  exact inf'_le (cost (D i)) (mem_univ π)

/-- `ok` can be a list of linear inequalities or a positive semidefinite test.
Only the tour points, not the objectives, choose the origin of the chart. -/
private def chart (hN : 3 ≤ N) (hs : ∀ i x y, D i x y = D i y x) (ha : 1 ≤ α)
    (L : AffineSubspace ℝ E) (ok : E → Prop) (p : Equiv.Perm (Fin N) → E)
    (w : I → E →ᵃ[ℝ] ℝ) (hp : ∀ π, p π ∈ L ∧ ok (p π))
    (hw : ∀ i, (∀ π, w i (p π) = cost (D i) π) ∧
      ∀ x, x ∈ L ∧ ok x → -1 * w i x ≤ -1 * (optimum (D i) / α)) :
    Data D (fun v : L.direction => ok (v.val +ᵥ p 1)) α := by
  choose π hπ using circuit_order hN
  let q (C : Circuit (Fin N)) : L.direction :=
    ⟨p (π C) -ᵥ p 1, AffineSubspace.vsub_mem_direction (hp _).1 (hp _).1⟩
  have back (C) : (q C).val +ᵥ p 1 = p (π C) := vsub_vadd _ _
  refine ⟨q, fun i => translated L (p 1) (w i), ?_, ?_, ?_⟩
  · intro C
    rw [back]
    exact (hp _).2
  · intro i C
    rw [at_translated, back, (hw i).1, (hπ C).price _ (hs i)]
  · intro i v hv
    have hb := (hw i).2 (v.val +ᵥ p 1)
      ⟨AffineSubspace.vadd_mem_of_mem_direction v.property (hp 1).1, hv⟩
    simp only [neg_one_mul,neg_le_neg_iff] at hb
    have h := (div_le_iff₀ (by linarith : 0 < α)).mp hb
    obtain ⟨σ,_,hσ⟩ := exists_mem_eq_inf' univ_nonempty (cost (D i))
    obtain ⟨C,hC⟩ := order_circuit hN σ
    refine ⟨C,?_⟩
    rw [hC.price _ (hs i), at_translated, ← hσ]
    unfold optimum at h
    linarith

/-- Size bound in the circuit model, without a restriction on the ambient space. -/
def CircuitBound (D : I → Distance (Fin N)) (α b : ℝ) : Prop :=
  ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R],
    (LP D E R α → b ≤ Fintype.card R) ∧ (SDP D E R α → b ≤ Fintype.card R)

/-- Transfer a circuit bound to the two optimization-problem complexities with
ordinary permutation inputs and a free affine subspace. -/
theorem of_circuits (hN : 3 ≤ N) (hs : ∀ i x y, D i x y = D i y x) {c a : ℝ}
    (h : ∀ α : ℝ, 1 ≤ α → α ≤ a → CircuitBound D α (Real.exp (c*N))) : Requires D c a := by
  intro α ha hb
  constructor
  · refine le_iInf₂ fun r ⟨d,L,s,p,w,hf,hw⟩ => ?_
    let H := fun j => translated L (p 1) (s j)
    have he (v : L.direction) : Feasible H v ↔ ∀ j, 0 ≤ s j (v.val +ᵥ p 1) := by
      simp only [Feasible, H, at_translated]
    let P : LP D L.direction (Fin r) α := ⟨H, by
      rw [funext fun v => propext (he v)]
      exact chart hN hs ha L (fun x => ∀ j, 0 ≤ s j x) p w hf (fun i => hw i (sound i))⟩
    apply ENat.natCast_le_natCast.mpr
    exact Nat.ceil_le.mpr (by simpa using (h _ ha hb L.direction (Fin r)).1 P)
  · refine le_iInf₂ fun r ⟨d,L,G,p,w,hf,hw⟩ => ?_
    let A : PSD.Pencil L.direction (Fin r) := ⟨G.linear.comp L.direction.subtype, G (p 1)⟩
    have he (v : L.direction) : A.ok v ↔ (G (v.val +ᵥ p 1)).PosSemidef := by
      rw [G.map_vadd]; rfl
    let P : SDP D L.direction (Fin r) α := ⟨A, by
      rw [funext fun v => propext (he v)]
      exact chart hN hs ha L (fun x => (G x).PosSemidef) p w hf (fun i => hw i (sound i))⟩
    apply ENat.natCast_le_natCast.mpr
    exact Nat.ceil_le.mpr (by simpa using (h _ ha hb L.direction (Fin r)).2 P)

end Lemmata.TspBounds
