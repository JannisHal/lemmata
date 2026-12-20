module

public import Lemmata.RLModelMismatch.Proof.Trap

@[expose] public section

namespace Lemmata.RLModelMismatch.Trap
open Lemmata.RL ProjectedFlow Filter Set
open scoped Topology
noncomputable section

private lemma posD (t) : 0 < D t := by unfold D; positivity

private lemma posF (t : ℝ) (ht : t ≤ 1) : 0 < F t := by
  unfold F
  rcases le_total t (-1/2) with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t)]
  · have hs : t^2 ≤ 1 := by nlinarith
    linarith only [hs,mul_le_mul_of_nonneg_right ht (sq_nonneg t)]

/-- The constraint interval contains every zero strictly in its interior. -/
theorem interior_solution : ∃ v ∈ Ioo (5:ℝ) 6, ∀ θ, loss θ = 0 ↔ θ = v := by
  have hz (θ) : loss θ = 0 ↔ F (θ-4) = 0 := by
    have := posD (θ-4)
    rw [(loss_formula θ).2.2,div_eq_zero_iff,sq_eq_zero_iff,or_iff_left (by positivity)]
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2) hc.continuousOn
    (show (0:ℝ) ∈ Icc (F 2) (F 1) by norm_num [F])
  have hl (x) (hx : F x = 0) : 1 < x := by_contra fun h => (posF _ (le_of_not_gt h)).ne' hx
  have hr : v < 2 := lt_of_le_of_ne hv.2 (by rintro rfl; norm_num [F] at he)
  have hanti : StrictAntiOn F (Ioi 1) := by
    intro x hx y hy hxy
    change 1 < x at hx
    unfold F
    linarith only [pow_lt_pow_left₀ hxy (by linarith : 0 ≤ x) (by decide : 2 ≠ 0),
      pow_lt_pow_left₀ hxy (by linarith : 0 ≤ x) (by decide : 3 ≠ 0)]
  refine ⟨v+4,⟨by linarith [hl v he],by linarith⟩,fun θ => ?_⟩
  rw [hz]; constructor
  · intro h; exact sub_eq_iff_eq_add.mp (hanti.injOn (hl _ h) (hl _ he) (h.trans he.symm))
  · rintro rfl; rwa [add_sub_cancel_right]

def P (t : ℝ) := 35 + 9*t + 6*t^2 + 24*t^3

theorem slope (θ : ℝ) : HasDerivAt loss
    (-(θ-4) * F (θ-4) * P (θ-4) / D (θ-4)^2) θ := by
  have ht := (hasDerivAt_id' θ).sub_const 4
  have hF := (((ht.pow 2).const_mul (3/2:ℝ)).const_sub (8:ℝ)).sub ((ht.pow 3).const_mul (3:ℝ))
  have hD := ((ht.pow 2).const_mul (4:ℝ)).const_add (1:ℝ)
  have hp := posD (θ-4)
  have hd := (hF.pow 2).div (hD.const_mul (2:ℝ)) (by change 2 * D (θ-4) ≠ 0; positivity)
  rw [show loss = (fun x => F (x-4)^2 / (2 * D (x-4))) from funext fun x => (loss_formula x).2.2]
  convert hd using 1
  · rfl
  simp only [F,D,P,Pi.sub_apply,Pi.pow_apply] at hp ⊢
  field_simp; ring

lemma smooth_slope : Continuous (deriv loss) := by
  rw [show deriv loss = _ from funext fun x => (slope x).deriv]
  unfold F D P; fun_prop (disch := intros; positivity)

lemma signs {x : ℝ} (hx : |x-4| ≤ 1/2) :
    (x < 4 → 0 < deriv loss x) ∧ (4 < x → deriv loss x < 0) := by
  have hb := abs_le.mp hx
  let t := x - 4
  have h₁ : -(1/2) ≤ t := hb.1
  have h₂ : t ≤ 1/2 := hb.2
  have hf := posF t (by linarith)
  have hp : 0 < P t := by
    unfold P
    have h : t^2 ≤ 1/4 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg t),h₁,h]
  rw [(slope x).deriv]
  have hd := posD t
  constructor
  · intro h; have hn : 0 < -t := by unfold t; linarith
    exact div_pos (mul_pos (mul_pos hn hf) hp) (sq_pos_of_pos hd)
  · intro h; have hn : -t < 0 := by unfold t; linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hf) hp) (sq_pos_of_pos hd)

/-- The repaired objective has a positive-loss interior equilibrium which is not a local minimum. -/
theorem nonminimum : loss 4 = 32 ∧ Equilibrium (-1) 9 loss 4 ∧ ¬ IsLocalMinOn loss (Icc (-1) 9) 4 := by
  have hd : HasDerivAt loss 0 4 := by simpa [D] using slope 4
  have hi : (4:ℝ) ∈ Ioo (-1) 9 := by constructor <;> norm_num
  refine ⟨by rw [(loss_formula 4).2.2]; norm_num [F,D],⟨⟨hi.1.le,hi.2.le⟩,0,hd,?_⟩,?_⟩
  · norm_num; exact interior_velocity hi _
  intro hmin
  have hm : ∀ᶠ x in 𝓝 (4:ℝ), loss 4 ≤ loss x := hmin.isLocalMin (Icc_mem_nhds hi.1 hi.2)
  have ha : StrictAntiOn loss (Icc (4:ℝ) (9/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (continuous_iff_continuousAt.mpr
      (fun x => (slope x).continuousAt)).continuousOn
    rw [interior_Icc]
    intro x hx
    exact (signs (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).2 hx.1
  have ht : ∀ᶠ x in 𝓝[>] (4:ℝ), x < 9/2 := eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (4:ℝ) < 9/2))
  have ht' : ∀ᶠ x in 𝓝[>] (4:ℝ), 4 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx',hh⟩ := (ht'.and (ht.and (eventually_nhdsWithin_of_eventually_nhds hm))).exists
  exact hh.not_gt (ha ⟨le_rfl,by norm_num⟩ ⟨le_of_lt hx,hx'.le⟩ hx)

/-- Actual classical solution segments start arbitrarily close to the equilibrium
and reach a fixed positive distance from it. Non-minimality alone would not prove this. -/
theorem escape (δ : ℝ) (hδ : 0 < δ) : ∃ T > 0, ∃ x, Segment (-1) 9 loss T x ∧
    |x 0 - 4| < δ ∧ |x T - 4| = 1/2 := by
  let a := 4 + min (δ/2) (1/4)
  have ha : 4 < a := by unfold a; exact lt_add_of_pos_right _ (by positivity)
  have hb : a < 9/2 := by unfold a; linarith [min_le_right (δ/2) (1/4:ℝ)]
  obtain ⟨T,hT,x,hx,h0,ht⟩ := escape_segment (by linarith : -1 < a) (by norm_num : (9:ℝ)/2 < 9) hb
    smooth_slope (fun y hy => (signs (x := y) (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)).2
      (ha.trans_le hy.1))
  refine ⟨T,hT,x,hx,?_,?_⟩
  · rw [h0,abs_of_pos (sub_pos.mpr ha)]; unfold a; linarith [min_le_left (δ/2) (1/4:ℝ)]
  · rw [ht]; norm_num

theorem stable_gap (x : ℝ) (hx : Stable (-1) 9 loss x) : 1/2 < |x - 4| := by
  by_contra! h
  have hb := abs_le.mp h
  have hd := interior_zero (show x ∈ Ioo (-1:ℝ) 9 from ⟨by linarith,by linarith⟩) hx.1
  rcases lt_trichotomy x 4 with hl|rfl|hr
  · exact ((signs h).1 hl).ne' hd
  · obtain ⟨δ,hδ,he⟩ := hx.2 (1/2) (by norm_num)
    obtain ⟨T,hT,y,hy,hy',hy''⟩ := escape δ hδ
    exact (he T hT y hy hy').ne hy''
  · exact ((signs h).2 hr).ne hd

end
end Lemmata.RLModelMismatch.Trap
