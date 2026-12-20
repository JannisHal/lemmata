module

public import Lemmata.RLModelMismatch.Proof.ODEExample
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Lemmata.RLModelMismatch.ProjectedFlow
open Lemmata.RL MeasureTheory Filter Function Set
open scoped Topology
noncomputable section

/-- A classical solution segment for the right projected negative half-gradient. -/
def Segment (l u : ℝ) (J : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, x t ∈ Icc l u ∧ ∃ v, HasDerivAt x v t ∧
    Tendsto (projectedQuotient (clip l u) (x t) (-deriv J (x t)/2)) (𝓝[>] 0) (𝓝 v)

/-- Lyapunov stability must in particular hold on every classical solution segment. -/
def Stable (l u : ℝ) (J : ℝ → ℝ) (p : ℝ) : Prop :=
  Equilibrium l u J p ∧ ∀ ε > 0, ∃ δ > 0, ∀ T > 0, ∀ x, Segment l u J T x →
    |x 0 - p| < δ → |x T - p| < ε

lemma interior_velocity {l u x : ℝ} (hx : x ∈ Ioo l u) (v : ℝ) :
    Tendsto (projectedQuotient (clip l u) x v) (𝓝[>] 0) (𝓝 v) := by
  have ht : Tendsto (fun h : ℝ => x + h * v) (𝓝[>] 0) (𝓝 x) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := x)).add (hi.mul_const v)
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (Ioo_mem_nhds hx.1 hx.2),self_mem_nhdsWithin] with h hh (h0 : 0 < h)
  rw [projectedQuotient,smul_eq_mul,smul_eq_mul,clip_eq ⟨hh.1.le,hh.2.le⟩,add_sub_cancel_left,
    inv_mul_cancel_left₀ h0.ne']

private lemma inverse_slope {F : ℝ → ℝ} (hc : Continuous F) (hm : StrictMono F) (x d : ℝ)
    (hd : HasDerivAt F d x) (hpos : 0 < d) : HasDerivAt (invFun F) d⁻¹ (F x) := by
  have he : ∀ᶠ y in 𝓝 (F x), F (invFun F y) = y := by
    have hl := hm (show x-1 < x by linarith)
    have hr := hm (show x < x+1 by linarith)
    filter_upwards [Icc_mem_nhds hl hr] with y hy
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc (by linarith : x-1 ≤ x+1) hc.continuousOn hy
    exact invFun_eq ⟨z,hz⟩
  have hi := leftInverse_invFun hm.injective x
  have h : ContinuousAt (invFun F) (F x) := by
    rw [ContinuousAt,hi]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [lt_mem_nhds (hm ha),he] with y hy hy' using hm.lt_iff_lt.mp (hy'.symm ▸ hy)
    · intro b hb
      filter_upwards [gt_mem_nhds (hm hb),he] with y hy hy' using hm.lt_iff_lt.mp (hy'.symm ▸ hy)
  exact HasDerivAt.of_local_left_inverse h (by rw [hi]; exact hd) hpos.ne' he

/-- Positive interior velocity on a closed interval gives an actual finite trajectory
from its left endpoint to its right endpoint. The inverse clock is the integral of 1/v. -/
theorem escape_segment {l u a b : ℝ} {J : ℝ → ℝ} (ha : l < a) (hb : b < u) (hab : a < b)
    (hc : Continuous (deriv J)) (hd : ∀ x ∈ Icc a b, deriv J x < 0) :
    ∃ T > 0, ∃ x, Segment l u J T x ∧ x 0 = a ∧ x T = b := by
  let v := fun x => -deriv J (clip a b x) / 2
  have hv : Continuous v := by unfold v clip; fun_prop
  have hp (x) : 0 < v x := by
    have ht := hd _ ((clip_nearest hab.le) x).1
    unfold v; linarith
  let f := fun x => (v x)⁻¹
  have hf : Continuous f := hv.inv₀ (fun x => (hp x).ne')
  let F := fun t => ∫ x in a..t, f x
  have hF (t) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hm : StrictMono F := strictMono_of_deriv_pos fun x => by rw [(hF x).deriv]; exact inv_pos.mpr (hp x)
  have hfc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have h0 : F a = 0 := by simp [F]
  have hi := leftInverse_invFun hm.injective
  refine ⟨F b,h0 ▸ hm hab,invFun F,?_,by rw [← h0]; exact hi a,hi b⟩
  intro t ht
  rw [← h0] at ht
  obtain ⟨y,hy,rfl⟩ := intermediate_value_Icc hab.le hfc.continuousOn ht
  have hxy : y ∈ Ioo l u := ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
  have h := inverse_slope hfc hm y (f y) (hF y) (inv_pos.mpr (hp y))
  rw [hi y]
  refine ⟨⟨hxy.1.le,hxy.2.le⟩,v y,by simpa only [f,inv_inv] using h,?_⟩
  unfold v; rw [clip_eq hy]; exact interior_velocity hxy _

end
end Lemmata.RLModelMismatch.ProjectedFlow
