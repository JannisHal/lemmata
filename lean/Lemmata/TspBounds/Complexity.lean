module

public import Lemmata.TspBounds.Bounds.Standard
public import Lemmata.TspBounds.Tours

/-! Interface for the paired construction. Its undirected circuits count
both orientations. The same affine-subspace elimination as in the two
full-distance constructions works once we account for that factor of two. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence FixedHost FixedHost.Rank.Graphic
open TspCount

variable {N : ℕ} {I E : Type} [AddCommGroup E] [Module ℝ E]
  {D : I → Distance (Fin N)} {α : ℝ}

private def data (hN : 3 ≤ N) (hs : ∀ i x y, D i x y = D i y x) {ok : E → Prop}
    (A : TspCount.Represents D (fun T => T) α ok) : Data D ok α := by
  choose π hπ using circuit_order hN
  refine ⟨fun C => A.point (Listed.tour (π C)), A.objective, fun _ => A.feasible _, ?_, ?_⟩
  · intro i C
    rw [A.exact_on, Listed.tour_cost, (hπ C).price _ (hs i)]
  · intro i v hv
    obtain ⟨T,ht⟩ := A.guarantee i v hv
    obtain ⟨σ,hσ⟩ := Listed.listing (by omega) T
    obtain ⟨C,hC⟩ := order_circuit hN σ
    refine ⟨C,?_⟩
    rw [hC.price _ (hs i), hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)

/-- The circuit model places no dimension restriction on the variable space. -/
def CircuitBound (D : I → Distance (Fin N)) (α b : ℝ) : Prop :=
  ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R],
    (LP D E R α → b ≤ Fintype.card R) ∧ (SDP D E R α → b ≤ Fintype.card R)

theorem listed_circuits (hN : 3 ≤ N) (hs : ∀ i x y, D i x y = D i y x) {c a : ℝ}
    (h : ∀ α : ℝ, 1 ≤ α → α ≤ a → CircuitBound D α (Real.exp (c*N))) :
    Listed.SizeBound D c a := by
  apply Listed.of_bound (M := D) (T := id) (Equiv.refl _) id (fun _ _ _ => rfl) (by omega)
  intro α ha hb E R _ _ _
  obtain ⟨hl,hsdp⟩ := h α ha hb E R
  exact ⟨fun H A => hl ⟨H,data hN hs A⟩,fun P A => hsdp ⟨P,data hN hs A⟩⟩

/-- Transfer a circuit bound to the two optimization-problem complexities. -/
theorem of_circuits (hN : 3 ≤ N) (hs : ∀ i x y, D i x y = D i y x) {c a : ℝ}
    (h : ∀ α : ℝ, 1 ≤ α → α ≤ a → CircuitBound D α (Real.exp (c*N))) : Requires D c a :=
  (listed_circuits hN hs h).requires

end Lemmata.TspBounds
