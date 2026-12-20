module

public import Lemmata.RL.Weighted

@[expose] public section

namespace Lemmata.RL.Weights
open Function Filter
open scoped Topology
noncomputable section

variable {S : Type*} [Fintype S] (E : Weights S) (K : Submodule ℝ (StateValues S))
  {F : StateValues S → StateValues S} {k : ℝ}

/-- A range-valued map need only contract on representable inputs. Even if the
ambient map expands, iteration from any starting input converges. -/
theorem restricted_limit (hm : ∀ x, F x ∈ K) (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ x ∈ K, ∀ y ∈ K, E.wNorm (F x - F y) ≤ k * E.wNorm (x - y)) :
    ∃ u ∈ K, IsFixedPt F u ∧ (∀ w, IsFixedPt F w → w = u) ∧
      ∀ x, Tendsto (fun n => F^[n] x) atTop (𝓝 u) := by
  obtain ⟨u,hu,hu',ht⟩ := E.weighted_iteration (F ∘ E.project K) hk hk₁
    (fun x y => (hl _ (E.project_mem K x) _ (E.project_mem K y)).trans
      (mul_le_mul_of_nonneg_left (E.project_nonexpansive K x y) hk))
  have hmem : u ∈ K := hu.eq ▸ hm (E.project K u)
  have hp (x) (hx : x ∈ K) : E.project K x = x := E.projector_fixed K hx
  refine ⟨u,hmem,?_,fun w hw => hu' w ?_,fun x => ?_⟩
  · have he := hu.eq
    rw [comp_apply, hp u hmem] at he
    exact he
  · have hw' : w ∈ K := hw.eq ▸ hm w
    rw [IsFixedPt, comp_apply, hp w hw']; exact hw
  · apply (tendsto_add_atTop_iff_nat 1).mp
    refine (ht (F x)).congr (fun n => ?_)
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply' F, ih, comp_apply, iterate_succ_apply' F,
        hp _ (hm _)]

/-- A residual at the projected comparator controls the error, without a global
contraction or any representability assumption on the comparator. -/
theorem residual_bound (hm : ∀ x, F x ∈ K) (hk : k < 1)
    (hl : ∀ x ∈ K, ∀ y ∈ K, E.wNorm (F x - F y) ≤ k * E.wNorm (x - y))
    {u : StateValues S} (hu : IsFixedPt F u) (v : StateValues S) : (
    let z := E.project K v
    let s := E.wNorm (F z - z)
    E.wNorm (u - v) ^ 2 ≤ E.wNorm (v - z) ^ 2 + (s / (1 - k)) ^ 2) := by
  intro z s
  have hmem : u ∈ K := hu.eq ▸ hm u
  have he : E.wNorm (u-z) ≤ s / (1-k) := by
    have hb : E.wNorm (u-z) ≤ E.wNorm (F u - F z) + s := by
      have h := E.wNorm_add_le (F u - F z) (F z - z)
      rw [sub_add_sub_cancel, hu.eq] at h
      rw [hu.eq]; exact h
    rw [le_div_iff₀ (sub_pos.mpr hk)]
    have ht := hl u hmem z (E.project_mem K v)
    linarith only [hb, ht]
  have hs := E.projection_loss_split K v u
  have hp : E.project K u = u := E.projector_fixed K hmem
  have hd : E.project K (u-v) = u-z := by
    change E.projector K (u-v) = _
    rw [map_sub, E.projector_fixed K hmem]; rfl
  rw [hp, hd, show E.wNorm (v-u) = E.wNorm (u-v) by
    rw [← neg_sub u v, wNorm, map_neg, norm_neg, wNorm]] at hs
  rw [hs, add_comm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (E.wNorm_nonneg _) he 2)

end
end Lemmata.RL.Weights
