module

public import Lemmata.TspBounds.Common.Formulation
public import Lemmata.TspBounds.Statement

/-! From a single-orbit successor on an arbitrary city type to a listing on
`Fin N`, and back. The same choice works on every price table. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Listed
open Equiv Finset TspCount
variable {N : ℕ} {V W : Type}

def rename (e : V ≃ W) (T : Tour V) : Tour W where
  visit := (e.symm.trans T.visit).trans e
  single := by
    intro f hf x y
    have hh := T.single (f ∘ e) (fun i => by simpa using hf (e i)) (e.symm x) (e.symm y)
    simpa using hh

lemma rename_cost [Fintype V] [Fintype W] (e : V ≃ W) (T : Tour V) (D : W → W → ℝ) :
    (rename e T).cost D = T.cost (fun a b => D (e a) (e b)) := by
  rw [Tour.cost, ← Equiv.sum_comp e]
  simp [rename,Tour.cost]

def tour (π : Perm (Fin N)) : Tour (Fin N) := ⟨cycle π.symm, single_cycle π.symm⟩

lemma tour_cost (π : Perm (Fin N)) (D : Fin N → Fin N → ℝ) :
    (tour π).cost D = cost D π := by
  rw [Tour.cost, ← Equiv.sum_comp π]
  simp [cost, tour, cycle]

/-- Conjugate the successor to the cyclic shift, independently of prices. -/
theorem listing (hN : 2 ≤ N) (T : Tour (Fin N)) :
    ∃ π : Perm (Fin N), ∀ D, cost D π = T.cost D := by
  let _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  let x : Fin N := Classical.arbitrary _
  have hc : T.visit.IsCycle := by
    refine ⟨x, T.ne x, fun y _ => ?_⟩
    exact (T.single (T.visit.SameCycle x) (fun _ => Perm.sameCycle_apply_right) x y).mp
      (Perm.SameCycle.refl _ _)
  have hs : T.visit.support = univ := by
    ext a
    exact iff_of_true (Perm.mem_support.mpr (T.ne _)) (mem_univ _)
  have conj : IsConj (finRotate N) T.visit := by
    rw [Perm.isConj_iff_cycleType_eq, cycleType_finRotate_of_le hN, hc.cycleType,
      hs, card_univ, Fintype.card_fin]
  obtain ⟨π, hπ⟩ := isConj_iff.mp conj
  refine ⟨π, fun D => ?_⟩
  rw [Tour.cost, ← Equiv.sum_comp π, ← hπ]
  simp [cost]

theorem attained (D : Fin N → Fin N → ℝ) : ∃ T : Tour (Fin N), T.cost D = optimum D := by
  obtain ⟨π, _, hπ⟩ := exists_mem_eq_inf' univ_nonempty (cost D)
  exact ⟨tour π, (tour_cost π D).trans hπ.symm⟩

end Lemmata.TspBounds.Listed
