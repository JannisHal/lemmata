module

public import Lemmata.RLModelMismatch.Proof.Policy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace Lemmata.RLModelMismatch

/-- A reference transition kernel and a strictly positive stationary probability law. -/
structure Exploration (S : Type*) [Fintype S] extends RL.Weights S where
  kernel : S → StateValues S
  prob : ∀ i, IsProbabilityRow (kernel i)
  stationary : ∀ j, ∑ i, weight i * kernel i j = weight j

namespace Exploration
open Function Filter
open scoped Topology
noncomputable section

open Lemmata.RL.Weights

variable {S : Type*} [Fintype S] (E : Exploration S)

/-- Jensen on each exploration row, followed by stationarity. -/
theorem kernel_abs_nonexpansive (x : StateValues S) :
    E.wNorm (fun i => ∑ j, E.kernel i j * |x j|) ≤ E.wNorm x := by
  rw [← sq_le_sq₀ (E.wNorm_nonneg _) (E.wNorm_nonneg _), E.wNorm_sq, E.wNorm_sq]
  calc
    _ ≤ ∑ i, E.weight i * ∑ j, E.kernel i j * x j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (E.pos i).le
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (f := E.kernel i) (g := fun j => E.kernel i j * x j ^ 2)
        (r := fun j => E.kernel i j * |x j|) (fun j _ => (E.prob i).1 j)
        (fun j _ => mul_nonneg ((E.prob i).1 j) (sq_nonneg _))
        (by intro j _; rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
      simpa only [(E.prob i).2, one_mul] using h
    _ = _ := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, E.stationary]

variable [Nonempty S]

/-- The directed weighted discrepancy of Lemma 4.2, including its normalization. -/
def discrepancy (U V : RowSet S) : ℝ :=
  sSup ((fun y => Metric.infDist (E.scale y) (E.scale '' U.carrier) / E.minWeight) '' V.carrier)

/-- The witness form of a bound on the weighted maximum of nearest-row distances. -/
theorem discrepancy_le_iff (U V : RowSet S) (b : ℝ) :
    E.discrepancy U V ≤ b ↔
    ∀ y ∈ V.carrier, ∃ x ∈ U.carrier, E.wNorm (y - x) / E.minWeight ≤ b := by
  have hc : Continuous E.scale := E.scale.toLinearMap.continuous_of_finiteDimensional
  have hf : Continuous (fun y => Metric.infDist (E.scale y) (E.scale '' U.carrier) / E.minWeight) :=
    ((Metric.continuous_infDist_pt _).comp hc).div_const _
  constructor
  · intro h y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := (U.compact.image hc).exists_infDist_eq_dist
      (U.nonempty.image _) (E.scale y)
    refine ⟨x, hx, ?_⟩
    rw [wNorm, map_sub, ← dist_eq_norm, ← he]
    exact le_trans (le_csSup (V.compact.image hf).bddAbove ⟨y, hy, rfl⟩) h
  · intro h
    apply csSup_le (V.nonempty.image _)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hb⟩ := h y hy
    rw [wNorm, map_sub, ← dist_eq_norm] at hb
    exact le_trans (div_le_div_of_nonneg_right
      (Metric.infDist_le_dist_of_mem (show E.scale x ∈ E.scale '' U.carrier from ⟨x, hx, rfl⟩))
      E.minWeight_pos.le) hb

/-- Lemma 4.2, with both signs of the support gap for nested sets. -/
theorem weighted_support_gap (U V : RowSet S) (hUV : U.carrier ⊆ V.carrier)
    {b : ℝ} (hb : E.discrepancy U V ≤ b) (v : StateValues S) :
    0 ≤ V.support v - U.support v ∧ V.support v - U.support v ≤ b * E.wNorm v := by
  obtain ⟨y, hy, heq⟩ := V.exists_support v
  obtain ⟨x, hx, hxy⟩ := (E.discrepancy_le_iff U V b).mp hb y hy
  refine ⟨sub_nonneg.mpr (U.support_mono V hUV v), ?_⟩
  calc
    V.support v - U.support v ≤ rowDot y v - rowDot x v := by
      rw [heq]; exact sub_le_sub_left (U.dot_le_support v hx) _
    _ = rowDot (y - x) v := (rowDot_sub_left ..).symm
    _ ≤ |rowDot (y - x) v| := le_abs_self _
    _ ≤ _ := (E.weighted_pairing _ _).trans (mul_le_mul_of_nonneg_right hxy (E.wNorm_nonneg v))

end
end Exploration
end Lemmata.RLModelMismatch
