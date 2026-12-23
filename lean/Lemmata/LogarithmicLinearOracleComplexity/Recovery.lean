module
public import Lemmata.LogarithmicLinearOracleComplexity.Saddle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C Y : Set E} {f : E → ℝ} {G : ℝ}

/-- T includes separation steps. Only I contributes to the mixture. -/
structure Cuts (ι E : Type*) where
  T : Finset ι
  I : Finset ι
  sub : I ⊆ T
  z : ι → E
  p : ι → E
  s : ι → E
  g : ι → E
  slack : ι → E → E → ℝ

namespace Cuts
variable (c : Cuts ι E)

structure Valid (C Y : Set E) (f : E → ℝ) (G : ℝ) : Prop where
  point : ∀ i ∈ c.I, c.z i ∈ Y
  grad : ∀ i ∈ c.I, Supports f Y (c.z i) (c.g i)
  atom : ∀ i ∈ c.I, Atom C (c.p i) (c.s i)
  prod : ∀ i ∈ c.I, ∀ y q, c.slack i y q =
    ⟪c.g i - c.p i, c.z i - y⟫ + ⟪c.z i - c.s i, c.p i - q⟫
  sep : ∀ i ∈ c.T, i ∉ c.I → ∀ y ∈ Y, ∀ q : E, ‖q‖ ≤ G → 0 ≤ c.slack i y q

def mix (w : ι → ℝ) := ∑ i ∈ c.I, w i • c.s i

theorem dropSep (v : c.Valid C Y f G) {w : ι → ℝ} (hw : ∀ i ∈ c.T, 0 ≤ w i)
    {y q : E} (hy : y ∈ Y) (hq : ‖q‖ ≤ G) :
    ∑ i ∈ c.I, w i * c.slack i y q ≤ ∑ i ∈ c.T, w i * c.slack i y q :=
  Finset.sum_le_sum_of_subset_of_nonneg c.sub fun i hi hn =>
    mul_nonneg (hw i hi) (v.sep i hi hn y hy q hq)

/-- Jensen and the penalty argument shared by the two evaluation locations. -/
theorem mixBound (point : ∀ i ∈ c.I, c.z i ∈ Y) (atom : ∀ i ∈ c.I, c.s i ∈ C)
    (hG : 0 ≤ G) (hC : Convex ℝ C) (hCY : C ⊆ Y) (hf : ConvexOn ℝ Y f) (hl : Lip f Y G)
    {w : ι → ℝ} (hw : ∀ i ∈ c.T, 0 ≤ w i) (hone : ∑ i ∈ c.I, w i = 1)
    {R : ℝ} {x : E} (bound : ∀ q : E, ‖q‖ ≤ G →
      ∑ i ∈ c.I, w i * (f (c.z i) - f x + (⟪q, c.s i⟫ - ⟪q, c.z i⟫)) ≤ R) :
    c.mix w ∈ C ∧ f (c.mix w) - f x ≤ R := by
  have hw' : ∀ i ∈ c.I, 0 ≤ w i := fun i hi => hw i (c.sub hi)
  have hs : c.mix w ∈ C := hC.sum_mem hw' hone atom
  refine ⟨hs, ?_⟩
  let z := ∑ i ∈ c.I, w i • c.z i
  have hz : z ∈ Y := hf.1.sum_mem hw' hone point
  have hj : f z ≤ ∑ i ∈ c.I, w i * f (c.z i) := hf.map_sum_le hw' hone point
  let q := radial G (c.mix w - z)
  have hq : ‖q‖ ≤ G := radial_norm hG _
  have aux := bound q hq
  have eq : ⟪q, c.mix w - z⟫ = G * ‖c.mix w - z‖ := radial_inner _ _
  rw [inner_sub_right] at eq
  simp only [mix, z, inner_sum, real_inner_smul_right] at eq
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hone, one_mul] at aux
  have hlip := hl _ (hCY hs) _ hz
  unfold mix at hlip ⊢
  dsimp only [z] at hlip hj
  linarith

/-- Feasible recovery. Any upper bound on the residual over the product works,
in particular the maximum over Q₁. The comparator can be any feasible x. -/
theorem recovery (v : c.Valid C Y f G) (hG : 0 ≤ G)
    (hC : Convex ℝ C) (hCY : C ⊆ Y) (hf : ConvexOn ℝ Y f) (hl : Lip f Y G)
    {w : ι → ℝ} (hw : ∀ i ∈ c.T, 0 ≤ w i) (hone : ∑ i ∈ c.I, w i = 1)
    {R : ℝ} (hr : ∀ y ∈ Y, ∀ q : E, ‖q‖ ≤ G → ∑ i ∈ c.T, w i * c.slack i y q ≤ R)
    {x : E} (hx : x ∈ C) : c.mix w ∈ C ∧ f (c.mix w) - f x ≤ R := by
  apply c.mixBound v.point (fun i hi => (v.atom i hi).1) hG hC hCY hf hl hw hone
  intro q hq
  have bound := (c.dropSep v hw (hCY hx) hq).trans (hr x (hCY hx) q hq)
  refine le_trans (Finset.sum_le_sum ?_) bound
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i (c.sub hi))
  have h := v.grad i hi x (hCY hx)
  rw [v.prod i hi, real_inner_comm (c.p i - q)]
  simp only [inner_sub_left, inner_sub_right] at h ⊢
  linarith [(v.atom i hi).2 x hx]

end Cuts

/-- Ceiling in the enclosing-ball theorem. The two conclusions are the threshold and accuracy
conditions for the ellipsoid certificate estimate. -/
def budget (d : ℕ) (D G ε : ℝ) : ℕ :=
  ⌈4 * (d : ℝ) * (2*d + 1) * Real.log (512*D*G/ε)⌉₊

theorem budget_spec {d : ℕ} (hd : 0 < d) {D G ε : ℝ}
    (he : 0 < ε) (hlt : ε < D*G) :
    let a := 4 * (d : ℝ) * (2*d+1)
    let T : ℝ := budget d D G ε
    64 ≤ Real.exp (T/a) ∧ 512*D*G * Real.exp (-(T/a)) ≤ ε := by
  intro a T
  have ha : 0 < a := by unfold a; positivity
  have h : Real.log (512*D*G/ε) ≤ T/a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact Nat.le_ceil _
  have hm := Real.exp_le_exp.mpr h
  have hpos : 0 < 512*D*G/ε := div_pos (by linarith) he
  rw [Real.exp_log hpos] at hm
  constructor
  · exact le_trans ((le_div_iff₀ he).mpr (by linarith)) hm
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ε]
    exact (div_le_iff₀ he).mp hm
end Lemmata.LogarithmicLinearOracleComplexity
