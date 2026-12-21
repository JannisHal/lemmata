module

public import Lemmata.RLModelMismatch.Proof.GTD

@[expose] public section

namespace Lemmata.RLModelMismatch.LinearGTD
open Lemmata.RL MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma scaled_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma coercive (f : H → ℝ) (hc : Continuous f) (hs : ∀ t : ℝ, ∀ x, f (t • x) = t^2 * f x)
    (hp : ∀ x, x ≠ 0 → 0 < f x) : ∃ m : ℝ, 0 < m ∧ ∀ x, m * ‖x‖^2 ≤ f x := by
  by_cases hn : (Metric.sphere (0 : H) 1).Nonempty
  · obtain ⟨y,hy,hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn hn hc.continuousOn
    refine ⟨f y,hp y (by rintro rfl; simp at hy),fun x => ?_⟩
    by_cases hx : x = 0
    · have h := hs 0 x; simp [hx] at h; simp [hx,h]
    have h : f y ≤ f (‖x‖⁻¹ • x) := hmin (scaled_mem hx)
    rw [hs, inv_pow, le_inv_mul_iff₀ (by positivity),mul_comm] at h
    exact h
  · refine ⟨1,zero_lt_one,fun x => ?_⟩
    have hx : x = 0 := by by_contra ht; exact hn ⟨_,scaled_mem ht⟩
    have h := hs 0 x; simp [hx] at h; simp [hx,h]

/-- A homogeneous quadratic that is strictly negative when the tracking error is zero
admits a uniform slow penalty plus a multiple of the squared tracking error. -/
private lemma slow_penalty (f : H × H → ℝ) (hc : Continuous f)
    (hs : ∀ t : ℝ, ∀ x, f (t • x) = t^2 * f x) (hp : ∀ u, u ≠ 0 → f (u,0) < 0) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ x, f x ≤ -m * ‖x.1‖^2 + C * ‖x.2‖^2 := by
  obtain ⟨m,hm,hl⟩ := coercive (fun u => -f (u,0)) (by fun_prop)
    (fun t x => by simpa [Prod.smul_mk] using congrArg Neg.neg (hs t (x,0)))
    (fun x hx => neg_pos.mpr (hp x hx))
  let g := fun x : H × H => f x + (m/2) * ‖x.1‖^2
  have hg : Continuous g := by unfold g; fun_prop
  let K := Metric.sphere (0 : H × H) 1 ∩ {x | 0 ≤ g x}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const hg)
  have hne (x : H × H) (hx : x ∈ K) : x.2 ≠ 0 := by
    rintro hz
    have ht : x.1 ≠ 0 := by
      intro h; have h0 : x = 0 := Prod.ext h hz
      have := hx.1; simp [h0] at this
    have h0 : 0 ≤ f (x.1,0) + m/2 * ‖x.1‖^2 := by
      rw [← hz]; exact hx.2
    linarith only [h0,hl x.1,mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr ht))]
  obtain ⟨B,hB⟩ := hK.bddAbove_image (hg.continuousOn.div
    (show ContinuousOn (fun x : H × H => ‖x.2‖^2) K by fun_prop)
    (fun x hx => by have := hne x hx; positivity))
  let C := max B 0
  have hC : 0 ≤ C := le_max_right ..
  have hb (x : H × H) (hx : x ∈ Metric.sphere (0 : H × H) 1) : g x ≤ C * ‖x.2‖^2 := by
    by_cases hz : 0 ≤ g x
    · have hx' : x ∈ K := ⟨hx,hz⟩
      have hn := hne x hx'
      apply (div_le_iff₀ (by positivity)).mp
      exact (show g x / ‖x.2‖^2 ≤ B from hB ⟨x,hx',rfl⟩).trans (le_max_left ..)
    · exact (le_of_not_ge hz).trans (by positivity)
  refine ⟨m/2, C, by positivity, hC, fun x => ?_⟩
  by_cases hx : x = 0
  · have h := hs 0 x; simp [hx] at h; simp [hx,h]
  have h := hb _ (scaled_mem hx)
  simp only [g,hs,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  have h' := (mul_le_mul_iff_right₀ (by positivity : 0 < (‖x‖⁻¹)^2)).mp
    (show (‖x‖⁻¹)^2 * g x ≤ (‖x‖⁻¹)^2 * (C * ‖x.2‖^2) by unfold g; linarith only [h])
  unfold g at h'; linarith only [h']

private lemma affine_growth (f : H × H → H) (hc : Continuous f)
    (hs : ∀ t : ℝ, ∀ x, f (t • x) - f 0 = t • (f x - f 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖^2 ≤ C * (1 + pairEnergy x) := by
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : H × H) 1).exists_bound_of_continuousOn
    (hc.sub (continuous_const (y := f 0))).continuousOn
  refine ⟨2*(B^2 + ‖f 0‖^2),by positivity,fun x => ?_⟩
  have hl : ‖f x - f 0‖^2 ≤ B^2 * pairEnergy x := by
    by_cases hx : x = 0
    · simp [hx,pairEnergy]
    have hb : ‖f (‖x‖⁻¹ • x) - f 0‖ ≤ B := hB _ (scaled_mem hx)
    rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at hb
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    rw [mul_pow,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Prod.norm_def]; unfold pairEnergy
    rcases max_choice ‖x.1‖ ‖x.2‖ with h|h <;> rw [h] <;> nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2‖]
  have h := norm_add_le (f x - f 0) (f 0)
  rw [sub_add_cancel] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  linarith only [hl,sq_nonneg (‖f x - f 0‖ - ‖f 0‖),sq_nonneg B,
    mul_nonneg (sq_nonneg ‖f 0‖) (pairEnergy_nonneg x)]

variable [Fintype J] (p : J → ℝ) (s : J → Observation H) (A W : H ≃L[ℝ] H)

/-- Nonsingularity of the finite Gram operator already implies uniform coercivity. -/
theorem gram_coercive (hp : IsProbabilityRow p) (hW : gram p s W) :
    ∃ m : ℝ, 0 < m ∧ ∀ u, m * ‖u‖^2 ≤ ⟪u,W u⟫ := by
  apply coercive (fun u => ⟪u,W u⟫) (by fun_prop)
    (fun t u => by rw [map_smul,real_inner_smul_left,real_inner_smul_right]; ring)
  intro x hx
  have he : ⟪x,W x⟫ = ∑ j, p j * ⟪(s j).φ,x⟫^2 := by
    rw [hW,inner_sum]; apply Finset.sum_congr rfl
    intro j _; rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm x]; ring
  rw [he]
  have hn (j) (_ : j ∈ Finset.univ) := mul_nonneg (hp.1 j) (sq_nonneg ⟪(s j).φ,x⟫)
  by_contra! hh
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hh (Finset.sum_nonneg hn))
  apply hx; apply W.injective; rw [map_zero,hW]
  apply Finset.sum_eq_zero
  intro j hj
  rcases mul_eq_zero.mp (hz j hj) with h|h
  · rw [h,zero_smul]
  · rw [sq_eq_zero_iff.mp h,zero_smul,smul_zero]

lemma sample_growth (tdc : Bool) (v : H) (L : H ≃L[ℝ] H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x j, ‖G s tdc v L x j‖^2 + ‖L (G s tdc v L x j)‖^2 +
      ‖Y s v L x j‖^2 ≤ C * (1 + pairEnergy x) := by
  have hy (j) (t : ℝ) (x) : Y s v L (t • x) j - Y s v L 0 j = t • (Y s v L x j - Y s v L 0 j) := by
    simp only [Y,unpack,Observation.fast,Observation.td,Prod.smul_fst,Prod.smul_snd, map_smul,
      Prod.fst_zero,Prod.snd_zero,map_zero,inner_sub_right,inner_add_right,inner_zero_right,real_inner_smul_right]
    module
  have hg (j) (t : ℝ) (x) : G s tdc v L (t • x) j - G s tdc v L 0 j = t • (G s tdc v L x j - G s tdc v L 0 j) := by
    have e (x) : G s tdc v L x j = ⟪(s j).φ,x.2 - L x.1⟫ • (s j).r + if tdc then Y s v L x j else 0 := rfl
    simp only [e,Prod.smul_fst,Prod.smul_snd,map_smul,Prod.fst_zero,Prod.snd_zero,
      map_zero,inner_sub_right,inner_zero_right,real_inner_smul_right]
    rw [show Y s v L (t • x) j = t • (Y s v L x j - Y s v L 0 j) + Y s v L 0 j from
      sub_eq_iff_eq_add.mp (hy j t x)]
    split <;> module
  have aux (j : J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖G s tdc v L x j‖^2 + ‖L (G s tdc v L x j)‖^2 +
      ‖Y s v L x j‖^2 ≤ C * (1 + pairEnergy x) := by
    have hY : Continuous (fun x => Y s v L x j) := by unfold Y unpack Observation.fast Observation.td; fun_prop
    have hG : Continuous (fun x => G s tdc v L x j) := by
      cases tdc <;> simp [G,unpack,Observation.fast,Observation.slow,Observation.td] <;> fun_prop
    obtain ⟨B,hB,hb⟩ := affine_growth _ hG (hg j)
    obtain ⟨C,hC,hc⟩ := affine_growth _ (L.continuous.comp hG) (fun t x => by
      simp only [Function.comp_apply,← map_sub,hg,map_smul])
    obtain ⟨D,hD,hd⟩ := affine_growth _ hY (hy j)
    refine ⟨B+C+D,by positivity,fun x => ?_⟩
    rw [add_mul,add_mul]; exact add_le_add (add_le_add (hb x) (hc x)) (hd x)
  choose C hC hb using aux
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j,fun x j => (hb j x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ _))
    (add_nonneg zero_le_one (pairEnergy_nonneg _))

lemma slow_estimate (hA : system p s A) (hW : gram p s W) (tdc : Bool)
    {μ : ℝ} (hμ : 0 < μ) (hw : ∀ u, μ * ‖u‖^2 ≤ ⟪u,W u⟫) : (
    let L := A.trans W.symm
    let g := G s tdc (A.symm (rhs p s)) L
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ x, ⟪x.1, ∑ j, p j • g x j⟫ + ⟪x.2, ∑ j, p j • L (g x j)⟫ ≤
      -m * ‖x.1‖^2 + C * ‖x.2‖^2) := by
  intro L g
  let F := fun x : H × H => A.toContinuousLinearMap.adjoint (x.2 - L x.1) + if tdc then -W x.2 else 0
  let f := fun x : H × H => ⟪x.1,F x⟫ + ⟪x.2,L (F x)⟫
  have he (x) : ∑ j, p j • g x j = F x := slow_mean p s A W hA hW tdc x
  have hc : Continuous f := by unfold f F; split <;> fun_prop
  have hs (t : ℝ) (x : H × H) : f (t • x) = t^2 * f x := by
    have hl : F (t • x) = t • F x := by
      unfold F; split <;> simp [map_smul,smul_sub,smul_add]
    simp only [f,hl,Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_left,real_inner_smul_right]; ring
  have hp (u : H) (hu : u ≠ 0) : f (u,0) < 0 := by
    have hne : L u ≠ 0 := fun h => hu (L.injective (h.trans (map_zero L).symm))
    have heq : A u = W (L u) := (W.apply_symm_apply _).symm
    have hp := (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hne))).trans_le (hw (L u))
    simp only [f,F,inner_zero_left,add_zero,map_zero,neg_zero,ite_self,zero_sub,
      ContinuousLinearMap.adjoint_inner_right,inner_neg_right,ContinuousLinearEquiv.coe_coe,heq]
    rw [real_inner_comm]; exact neg_neg_of_pos hp
  obtain ⟨m,C,hm,hC,hf⟩ := slow_penalty f hc hs hp
  refine ⟨m,C,hm,hC,fun x => ?_⟩
  have hl : ∑ j, p j • L (g x j) = L (F x) := by rw [← he,map_sum]; simp only [map_smul]
  rw [hl,he]; exact hf x

end
end Lemmata.RLModelMismatch.LinearGTD
