module

public import Lemmata.RLModelMismatch.Proof.Weighted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace Lemmata.RLModelMismatch
open Filter
open scoped RealInnerProductSpace Topology
noncomputable section

export Lemmata.RL (projectedResidual residual_loss_derivative gramOp fittedWeight
  moment_projection feature_loss_derivative)

/-- At a differentiability point every active row gives the same derivative.
This does not infer differentiability from continuity of the support. -/
theorem RowSet.active_derivative {S : Type*} [Fintype S] (U : RowSet S)
    (v : ℝ → StateValues S) (dv : StateValues S) {t d : ℝ}
    (hv : ∀ i, HasDerivAt (fun s => v s i) (dv i) t)
    (hs : HasDerivAt (fun s => U.support (v s)) d t) {p : StateValues S}
    (hp : p ∈ U.carrier) (he : U.support (v t) = rowDot p (v t)) : d = rowDot p dv := by
  have hd : HasDerivAt (fun s => rowDot p (v s)) (rowDot p dv) t :=
    HasDerivAt.fun_sum fun i _ => (hv i).const_mul (p i)
  have hm : IsLocalMin (fun s => U.support (v s) - rowDot p (v s)) t := by
    apply Eventually.of_forall
    intro s
    simp only [he, sub_self]
    exact sub_nonneg.mpr (U.dot_le_support (v s) hp)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hs.sub hd))

namespace NonlinearExample
/-- With common feasible offsets `(u,-u)`, `|u| ≤ 1/2`, and a uniform nominal row,
the support on the value vector `(t,0)` equals `max t 0`. -/
theorem kink_support (t : ℝ) : IsGreatest
    ((fun u : ℝ => (1/2 + u) * t) '' Set.Icc (-(1/2)) (1/2)) (max t 0) := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h]
    refine ⟨⟨-(1/2), ⟨le_rfl, by norm_num⟩, by ring⟩, ?_⟩
    rintro _ ⟨u, ⟨hu, _⟩, rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h
  · rw [max_eq_left h]
    refine ⟨⟨1/2, ⟨by norm_num, le_rfl⟩, by ring⟩, ?_⟩
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
    exact mul_le_of_le_one_left h (by linarith)

def kinkLoss (d t : ℝ) : ℝ := (t - 1 - d * max t 0)^2 / 2

/-- Linear features and nonsingular Gram matrix do not force differentiability,
even for the corrected loss. The one-sided derivatives are -1 and d-1. -/
theorem kink {d : ℝ} (hd : 0 < d) : ¬DifferentiableAt ℝ (kinkLoss d) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hl : HasDerivWithinAt (kinkLoss d) (-1) (Set.Iic 0) 0 := by
    have he := (((ht.sub_const 1).pow 2).div_const 2)
    norm_num at he
    apply he.hasDerivWithinAt.congr_of_mem _ (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl)
    intro t h
    simp [kinkLoss, max_eq_right (Set.mem_Iic.mp h)]
  have hr : HasDerivWithinAt (kinkLoss d) (d-1) (Set.Ici 0) 0 := by
    have he := ((((ht.sub_const 1).sub (ht.const_mul d)).pow 2).div_const 2)
    norm_num at he
    convert he.hasDerivWithinAt.congr_of_mem (f₁ := kinkLoss d) (s := Set.Ici 0)
      (fun t h => by simp [kinkLoss, max_eq_left (Set.mem_Ici.mp h)]) (by exact le_rfl) using 1
    ring
  intro h
  have ha := hl.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hb := hr.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [h.derivWithin (uniqueDiffWithinAt_Iic 0)] at ha
  rw [h.derivWithin (uniqueDiffWithinAt_Ici 0)] at hb
  linarith

end NonlinearExample
end
end Lemmata.RLModelMismatch
