module
public import Lemmata.LogarithmicLinearOracleComplexity.EnclosingBall
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extra term incurred when transporting the affine model from s to z. -/
theorem modelDeficit {Y : Set E} {f : E → ℝ} {s z g x : E}
    (hg : Supports f Y s g) (hz : z ∈ Y) (hx : x ∈ Y) :
    let loss := f z - (f s + ⟪g,z-s⟫)
    0 ≤ loss ∧ f z - f x - loss ≤ ⟪g,z-x⟫ := by
  intro loss
  refine ⟨sub_nonneg.mpr (hg _ hz),?_⟩
  have h := hg _ hx
  unfold loss
  simp only [inner_sub_right] at h ⊢
  linarith

/-- Recovery with the additional weighted model error when evaluating at the atoms. -/
theorem atomRecovery {ι : Type*} (c : Cuts ι E) {C Y : Set E} {f : E → ℝ} {G : ℝ}
    (point : ∀ i ∈ c.I, c.z i ∈ Y) (atom : ∀ i ∈ c.I, Atom C (c.p i) (c.s i))
    (grad : ∀ i ∈ c.I, Supports f Y (c.s i) (c.g i))
    (prod : ∀ i ∈ c.I, ∀ y q, c.slack i y q =
      ⟪c.g i - c.p i, c.z i - y⟫ + ⟪c.z i - c.s i, c.p i - q⟫)
    (sep : ∀ i ∈ c.T, i ∉ c.I → ∀ y ∈ Y, ∀ q : E, ‖q‖ ≤ G → 0 ≤ c.slack i y q)
    (hG : 0 ≤ G) (hC : Convex ℝ C) (hCY : C ⊆ Y) (hf : ConvexOn ℝ Y f) (hl : Lip f Y G)
    {w : ι → ℝ} (hw : ∀ i ∈ c.T, 0 ≤ w i) (hone : ∑ i ∈ c.I, w i = 1)
    {R : ℝ} (hr : ∀ y ∈ Y, ∀ q : E, ‖q‖ ≤ G → ∑ i ∈ c.T, w i * c.slack i y q ≤ R)
    {x : E} (hx : x ∈ C) :
    let loss := fun i => f (c.z i) - (f (c.s i) + ⟪c.g i,c.z i-c.s i⟫)
    c.mix w ∈ C ∧ f (c.mix w) - f x ≤ R + ∑ i ∈ c.I, w i * loss i := by
  intro loss
  apply c.mixBound point (fun i hi => (atom i hi).1) hG hC hCY hf hl hw hone
  intro q hq
  have drop : ∑ i ∈ c.I, w i * c.slack i x q ≤ R :=
    (Finset.sum_le_sum_of_subset_of_nonneg c.sub fun i hi hn =>
      mul_nonneg (hw i hi) (sep i hi hn _ (hCY hx) q hq)).trans (hr _ (hCY hx) q hq)
  refine le_trans ?_ (add_le_add_left drop _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_add,prod i hi,real_inner_comm (c.p i - q)]
  apply mul_le_mul_of_nonneg_left _ (hw i (c.sub hi))
  have h := (modelDeficit (grad i hi) (point i hi) (hCY hx)).2
  simp only [loss,inner_sub_left,inner_sub_right] at h ⊢
  linarith [(atom i hi).2 _ hx]

/-- An interior query where a valid extension subgradient at the
unique LMO atom violates the supporting inequality needed at z. -/
theorem atomExample :
    (let C := Icc (0:ℝ) 1
    let Y := Metric.closedBall (0:ℝ) 1
    let z : ℝ := -1/2
    let p : ℝ := -1/2
    let f : ℝ → ℝ := fun y => ‖y‖
    C ⊆ Y ∧ z ∈ interior Y ∧ z ∉ C ∧ ‖p‖ < 1 ∧ ConvexOn ℝ Y f ∧ Lip f Y 1 ∧
    Atom C p 1 ∧ (∀ s, Atom C p s → s = 1) ∧ Supports f Y 1 1 ∧
    (0:ℝ) ∈ C ∧ (∀ x ∈ C, f 0 ≤ f x) ∧
    f z - (f 1 + ⟪(1:ℝ),z-1⟫) = 1 ∧ ⟪(1:ℝ),z-0⟫ < f z - f 0) := by
  intro C Y z p f
  refine ⟨?_,Metric.ball_subset_interior_closedBall ?_,?_,?_,convexOn_norm (convex_closedBall _ _),
    ?_,⟨by norm_num [C],?_⟩,?_,?_,by norm_num [C],?_,?_,?_⟩
  · intro y hy
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hy.1]
    exact hy.2
  · norm_num [z,Metric.mem_ball,Real.norm_eq_abs]
  · norm_num [z,C]
  · norm_num [p,Real.norm_eq_abs]
  · intro x _ y _
    simpa [f,add_comm] using norm_le_norm_sub_add x y
  · intro y hy
    simp only [Real.inner_apply,p]
    linarith [hy.2]
  · intro s hs
    have h := hs.2 1 (by norm_num [C])
    simp only [Real.inner_apply,p] at h
    linarith [hs.1.2]
  · intro y _
    norm_num [f,Real.inner_apply,Real.norm_eq_abs]
    linarith [le_abs_self y]
  · intro x _
    simp [f]
  · norm_num [f,z,Real.inner_apply,Real.norm_eq_abs]
  · norm_num [f,z,Real.inner_apply,Real.norm_eq_abs]
end Lemmata.LogarithmicLinearOracleComplexity.Ell
