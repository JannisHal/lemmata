module

public import Lemmata.RLModelMismatch.Proof.GradientLimit
public import Lemmata.RLModelMismatch.Proof.TrapRun

@[expose] public section

namespace Lemmata.RLModelMismatch.Trap
open Lemmata.RL ProjectedFlow MeasureTheory Filter Set
open SignedExample (two)
open scoped Topology RealInnerProductSpace
noncomputable section

/-- The same observations as in the counterexample, with the deterministic successor
already substituted. -/
def obs (x : ℝ) (i : Fin 2) : NonlinearGTD.Observation ℝ :=
  ⟨td x i,φ x i,model.discount * (φ x 1 + μ x),H i • ContinuousLinearMap.id ℝ ℝ⟩

def fit (x : ℝ) := F (x-4) / D (x-4)

lemma directions_eq (tdc : Bool) (x w : ℝ) (i : Fin 2) :
    directions tdc x w i = ((obs x i).slow tdc w,(obs x i).fast w) := by
  cases tdc <;> simp [directions,obs,NonlinearGTD.Observation.slow,NonlinearGTD.Observation.fast,
    NonlinearGTD.Observation.residual] <;> ring_nf <;> simp

private lemma bounded {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 9) (i : Fin 2) : (obs x i).Bounded 100 := by
  obtain ⟨hl,hu⟩ := hx
  have hs : (x-4)^2 ≤ 25 := by nlinarith
  constructor
  · fin_cases i <;> norm_num [obs,(td_formula x).1,two,abs_le] <;> constructor <;> nlinarith
  · fin_cases i <;> norm_num [obs,φ,two]
    linarith [show |x-4| ≤ 5 from abs_le.mpr ⟨by linarith,by linarith⟩]
  · norm_num [obs,model,φ,two,μ]
    linarith [show |-(2*(x-4))+2*(1+2*(x-4))| ≤ 12 from abs_le.mpr ⟨by linarith,by linarith⟩]
  · intro w; fin_cases i <;> norm_num [obs,H,two,abs_mul]; linarith [abs_nonneg w]

private lemma taylor {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 9) (hy : y ∈ Icc (-1:ℝ) 9)
    (i : Fin 2) : (obs x i).Taylor (obs y i) (y-x) 100 := by
  obtain ⟨hl,hu⟩ := hx
  obtain ⟨hl',hu'⟩ := hy
  constructor
  · have he (c : ℝ) (hc : |c| ≤ 100) : |c*(y-x)| ≤ 100*‖y-x‖ := by
      rw [abs_mul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    fin_cases i
    · apply le_trans _ (he ((y+x-8)/2) (abs_le.mpr ⟨by linarith,by linarith⟩))
      apply le_of_eq; congr 1; norm_num [obs,(td_formula x).1,(td_formula y).1,two]; ring
    · apply le_trans _ (he (1+3/2*(y+x-8)) (abs_le.mpr ⟨by linarith,by linarith⟩))
      apply le_of_eq; congr 1; norm_num [obs,(td_formula x).1,(td_formula y).1,two]; ring
  · fin_cases i <;> norm_num [obs,φ,two]
    rw [show -(2*(y-4))+2*(x-4) = -2*(y-x) by ring,abs_mul]
    norm_num; linarith [abs_nonneg (y-x)]
  · fin_cases i <;> norm_num [obs,Real.inner_apply,φ,μ,model,(td_formula x).1,(td_formula y).1,two,sq_abs,abs_le] <;>
      constructor <;> nlinarith [sq_nonneg (y-x)]
  · intro w
    have he : ⟪(obs y i).φ-(obs x i).φ,w⟫-⟪(obs x i).Hess w,y-x⟫ = 0 := by
      fin_cases i <;> norm_num [obs,φ,H,two,Real.inner_apply]; ring
    rw [he,abs_zero]; positivity

/-- The negative example meets the hypotheses of the positive result. -/
theorem smooth_data : NonlinearGTD.Regular (Icc (-1) 9) ref.weight obs 100 (1/2) ∧
    NonlinearGTD.Fitted (Icc (-1) 9) ref.weight obs fit ∧
    ∀ x, NonlinearGTD.field ref.weight obs fit x = -deriv loss x/2 := by
  refine ⟨⟨by norm_num,by norm_num,fun _ => bounded,fun _ hx _ => taylor hx,?_⟩,?_,?_⟩
  · intro x _ w
    norm_num [NonlinearGTD.quadratic,Fin.sum_univ_two,obs,φ,ref,two,Real.inner_apply]
    nlinarith [sq_nonneg (w * (x-4))]
  · intro x _
    simpa only [directions_eq,NonlinearGTD.drift,fit,smul_eq_mul] using (fitted_drift false x).1
  · intro x
    simpa only [directions_eq,NonlinearGTD.field,fit,smul_eq_mul] using (fitted_drift false x).2

lemma eq_set : NonlinearGTD.stationary (Icc (-1) 9) ref.weight obs fit =
    {x | Equilibrium (-1) 9 loss x} := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,deriv loss x,(slope x).differentiableAt.hasDerivAt,?_⟩
    rw [← smooth_data.2.2 x]
    exact (projected_stationary (convex_Icc ..) (clip_nearest (by norm_num)) hx _).mpr h
  · rintro ⟨hx,d,hd,ht⟩
    refine ⟨hx,?_⟩
    rw [smooth_data.2.2,hd.deriv]
    exact (projected_stationary (convex_Icc ..) (clip_nearest (by norm_num)) hx _).mp ht

lemma finite_eq : {x | Equilibrium (-1) 9 loss x}.Finite := by
  obtain ⟨v,_,hv⟩ := interior_solution
  have hc : Continuous P := by unfold P; fun_prop
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num : (-2:ℝ) ≤ -1) hc.continuousOn
    (show (0:ℝ) ∈ Icc (P (-2)) (P (-1)) by norm_num [P])
  have hm : StrictMono P := by
    intro a b hab
    have hp : 0 < 9 + 6*(a+b) + 24*(a^2+a*b+b^2) := by
      linarith only [sq_nonneg (a+b+1/6),sq_nonneg (a-b)]
    unfold P; linarith only [mul_pos (sub_pos.mpr hab) hp]
  apply (show ({-1,9,4,v,t+4} : Set ℝ).Finite by simp).subset
  intro x hx
  by_cases hl : x = -1
  · simp [hl]
  by_cases hu : x = 9
  · simp [hu]
  have hi := interior_zero (show x ∈ Ioo (-1:ℝ) 9 from
    ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hl),lt_of_le_of_ne hx.1.2 hu⟩) hx
  rw [(slope x).deriv,div_eq_zero_iff,or_iff_left (by unfold D; positivity),mul_eq_zero,mul_eq_zero] at hi
  rcases hi with (h|h)|h
  · have : x = 4 := sub_eq_zero.mp (neg_eq_zero.mp h)
    simp [this]
  · have : x = v := (hv x).mp (by rw [(loss_formula x).2.2,h]; norm_num)
    simp [this]
  · have : x = t+4 := sub_eq_iff_eq_add.mp (hm.injective (h.trans ht.symm))
    simp [this]

/-- Despite failure of attraction to the stable set, both recursions converge almost
surely to individual equilibria, with the correct fast limit. -/
theorem point_limit {r : ℝ} (hr : 1/2 < r) (hr₁ : r < 1) (tdc : Bool) :
    ∀ᵐ ω ∂law, ∃ z, Equilibrium (-1) 9 loss z ∧
      Tendsto (fun n => (run tdc r (fun k => ω (k,())) n).1) atTop (𝓝 z) ∧
      Tendsto (fun n => (run tdc r (fun k => ω (k,())) n).2) atTop (𝓝 (fit z)) := by
  let X := fun n (ω : Draws) => ω (n,())
  have hc : Summable fun n => slow n^2/fast r n := by
    apply ((power_charge hr₁).mul_left (1/8:ℝ)).congr
    intro n; unfold slow fast; ring
  have hs : RowSampling law (pastDraws Unit (Fin 2)) (fun _ : Unit => ref.weight)
      (fun n ω _ => X n ω) := (product_sampling prob row).2
  have he (n) (ω : Draws) : NonlinearGTD.run (clip (-1) 9) obs tdc slow (fast r) 0 0 X n ω =
      run tdc r (fun k => ω (k,())) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [NonlinearGTD.run,ih,run]; simp only [step,directions_eq,smul_eq_mul,X]
  have : IsProbabilityMeasure law := productLaw_probability prob row
  filter_upwards [smooth_data.1.limit (row ()) smooth_data.2.1 isCompact_Icc (convex_Icc ..)
    (clip_nearest (by norm_num)) hs (steps hr hr₁) hc tdc (show (0:ℝ) ∈ Icc (-1) 9 by constructor <;> norm_num) 0]
    with ω hw
  simpa only [he,eq_set,mem_ofPred_eq] using hw.2.2.2 (by rw [eq_set]; exact finite_eq)

/-- On the two-draw event the fast weight converges to eight even for GTD2. So the
limit pair is fully fitted and the slow parameter is nevertheless unstable. -/
theorem trapped_limit {r : ℝ} (hr : 1/2 < r) (hr₁ : r < 1) :
    ∀ᵐ ω ∂law, ω ∈ first 0 ∩ first 1 → ∀ tdc,
      Tendsto (run tdc r (fun k => ω (k,()))) atTop (𝓝 (4,8)) := by
  filter_upwards [ae_all_iff.mpr (point_limit hr hr₁)] with ω hw
  intro hω tdc
  obtain ⟨z,_,ht,hf⟩ := hw tdc
  have he : z = 4 := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 2] with n hn using
      (trapped r (fun k => ω (k,())) hω.1 hω.2 tdc n hn).1.symm))
  subst z
  rw [show fit 4 = 8 by norm_num [fit,F,D]] at hf
  exact ht.prodMk_nhds hf

end
end Lemmata.RLModelMismatch.Trap
