module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Module

@[expose] public section

namespace Lemmata.RL
open Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H}
  {Γ : H → H} {x : H}

/-- A nearest-point map, not an assumed derivative of that map. -/
def NearestMap (C : Set H) (Γ : H → H) :=
  ∀ u, Γ u ∈ C ∧ ∀ z ∈ C, ‖u - Γ u‖ ≤ ‖u - z‖

theorem nearest_exists (hne : C.Nonempty) (hcomp : IsComplete C) (hc : Convex ℝ C) :
    ∃ Γ, NearestMap C Γ := by
  choose Γ hΓ he using exists_norm_eq_iInf_of_complete_convex hne hcomp hc
  refine ⟨Γ, fun u => ⟨hΓ u,fun z hz => ?_⟩⟩
  rw [he]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨z,hz⟩ : C)

/-- The directional difference quotient in the projected ODE. -/
def projectedQuotient (Γ : H → H) (x v : H) (h : ℝ) : H := h⁻¹ • (Γ (x + h • v) - x)

/-- Closed tangent cone of a convex set at a feasible point. -/
def feasibleCone (C : Set H) (x : H) : Set H :=
  closure {w | ∀ᶠ h : ℝ in 𝓝[>] 0, x + h • w ∈ C}

lemma feasibleCone_convex (hc : Convex ℝ C) (x : H) : Convex ℝ (feasibleCone C x) := by
  apply Convex.closure
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hu hv ⊢
  filter_upwards [hu,hv] with h h₁ h₂
  have hw := hc h₁ h₂ ha hb hab
  rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
    smul_comm a h, smul_comm b h, ← smul_add] at hw

lemma feasible_ray (hc : Convex ℝ C) (hx : x ∈ C) {y : H} (hy : y ∈ C)
    {t : ℝ} (ht : 0 < t) : t⁻¹ • (y - x) ∈ feasibleCone C x := by
  apply subset_closure
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)]
    with h hh hl
  have hp : 0 ≤ h / t := div_nonneg (Set.mem_Ioi.mp hh).le ht.le
  have hq : h / t ≤ 1 := (div_le_one ht).mpr hl.le
  have hw := hc hx hy (sub_nonneg.mpr hq) hp (sub_add_cancel _ _)
  rw [smul_smul, ← div_eq_mul_inv]
  convert hw using 1
  module

/-- For convex constraints the *right* derivative is the metric projection onto
unilateral feasible directions. Smooth boundary and compactness are unnecessary. -/
theorem projected_velocity [CompleteSpace H] (hc : Convex ℝ C) (hΓ : NearestMap C Γ)
    (hx : x ∈ C) (v : H) :
    ∃ w ∈ feasibleCone C x, (∀ z ∈ feasibleCone C x, ‖v - w‖ ≤ ‖v - z‖) ∧
      Tendsto (projectedQuotient Γ x v) (𝓝[>] 0) (𝓝 w) := by
  let K := feasibleCone C x
  have hne : K.Nonempty := ⟨_,feasible_ray hc hx hx zero_lt_one⟩
  have hk := feasibleCone_convex hc x
  obtain ⟨w, hw, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete hk v
  have hnormal := (norm_eq_iInf_iff_real_inner_le_zero hk hw).mp hmin
  refine ⟨w,hw,fun z hz => ?_,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · rw [hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨z,hz⟩ : K)
  have hopen : IsOpen {z | ‖v - z‖ ^ 2 < ‖v - w‖ ^ 2 + ε ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨z,hz,hfeas⟩ := mem_closure_iff.mp hw _ hopen
    (show ‖v - w‖ ^ 2 < ‖v - w‖ ^ 2 + ε ^ 2 by nlinarith)
  change ‖v - z‖ ^ 2 < ‖v - w‖ ^ 2 + ε ^ 2 at hz
  filter_upwards [self_mem_nhdsWithin,hfeas] with h hp hf
  have hh : 0 < h := hp
  let u := projectedQuotient Γ x v h
  have hu : u ∈ K := feasible_ray hc hx (hΓ _).1 hh
  have hproj : ‖v - u‖ ≤ ‖v - z‖ := by
    have hb := (hΓ (x + h • v)).2 _ hf
    have he : Γ (x + h • v) = x + h • u := by
      unfold u projectedQuotient
      rw [smul_inv_smul₀ hh.ne', add_sub_cancel]
    rw [he, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← smul_sub, ← smul_sub,
      norm_smul, norm_smul] at hb
    exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr hh.ne')
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hproj 2).trans_lt hz
  rw [show v - u = (v - w) - (u - w) by abel, norm_sub_sq_real] at hsq
  change dist u w < ε
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
  linarith only [hsq, hnormal u hu]

/-- The zero-velocity condition for a projected flow is a variational inequality. -/
theorem projected_stationary [CompleteSpace H] (hc : Convex ℝ C) (hΓ : NearestMap C Γ)
    (hx : x ∈ C) (v : H) :
    Tendsto (projectedQuotient Γ x v) (𝓝[>] 0) (𝓝 0) ↔ ∀ y ∈ C, ⟪v,y - x⟫ ≤ 0 := by
  constructor
  · intro h y hy
    obtain ⟨w, hw, hmin, ht⟩ := projected_velocity hc hΓ hx v
    obtain rfl : w = 0 := tendsto_nhds_unique ht h
    have hm : ‖v - 0‖ = ⨅ z : feasibleCone C x, ‖v - z‖ := by
      have : Nonempty (feasibleCone C x) := ⟨⟨0,hw⟩⟩
      exact le_antisymm (le_ciInf fun z => hmin _ z.property)
        (ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨0,hw⟩ : feasibleCone C x))
    have hb := (norm_eq_iInf_iff_real_inner_le_zero (feasibleCone_convex hc x) hw).mp hm
      _ (feasible_ray hc hx hy zero_lt_one)
    simpa using hb
  · intro h
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    let y := Γ (x + t • v)
    have hb : ‖(x + t • v) - y‖ ≤ ‖(x + t • v) - x‖ := (hΓ _).2 _ hx
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [show x + t • v - y = t • v - (y - x) by abel, add_sub_cancel_left,
      norm_sub_sq_real, real_inner_smul_left] at hs
    have hz : y = x := sub_eq_zero.mp (norm_le_zero_iff.mp (by
      nlinarith only [hs, mul_nonpos_of_nonneg_of_nonpos ht'.le (h y (hΓ _).1)]))
    simp [projectedQuotient, show Γ (x + t • v) = x from hz]

end
end Lemmata.RL
