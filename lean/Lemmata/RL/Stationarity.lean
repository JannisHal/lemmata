module

public import Lemmata.RL.TrackingLimit

@[expose] public section

namespace Lemmata.RL
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A two-sided quadratic model implies continuity even if the given field is not
assumed continuous at the boundary. -/
lemma continuous_of_model {C : Set H} {F : H → ℝ} {g : H → H} {L : ℝ}
    (h : ∀ x ∈ C, ∀ y ∈ C, |F y - F x + 2 * ⟪g x,y-x⟫| ≤ L * ‖y-x‖^2) : ContinuousOn F C := by
  intro x hx
  have ht : Tendsto (fun y : H => y-x) (𝓝[C] x) (𝓝 0) := by
    have hi : Tendsto (fun y : H => y) (𝓝[C] x) (𝓝 x) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hi.sub_const x
  have hl : Tendsto (fun y => L * ‖y-x‖^2) (𝓝[C] x) (𝓝 0) := by
    simpa using (ht.norm.pow 2).const_mul L
  have hv : Tendsto (fun y => 2 * ⟪g x,y-x⟫) (𝓝[C] x) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := g x)).inner ht).const_mul (2:ℝ)
  have he : Tendsto (fun y => F y - F x + 2 * ⟪g x,y-x⟫) (𝓝[C] x) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (by
      filter_upwards [self_mem_nhdsWithin] with y hy using h x hx y hy) hl
  change Tendsto F (𝓝[C] x) (𝓝 (F x))
  simpa only [add_sub_cancel_right,sub_add_cancel,sub_zero,zero_add] using (he.sub hv).add_const (F x)

/-- For convex objectives the projected stationary set is exactly the minimizer set. -/
theorem ProjectedLoss.stationary_iff_min (P : ProjectedLoss H) (h : ConvexOn ℝ P.C P.J) (x : H) :
    P.Stationary x ↔ x ∈ P.C ∧ IsMinOn P.J P.C x := by
  constructor
  · intro hs
    refine ⟨hs.1,fun y hy => ?_⟩
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, P.J x - P.J y ≤ t * (P.L * ‖y-x‖^2) := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t (ht : 0 < t) ht'
      have ha := sub_nonneg.mpr ht'.le
      have hm := P.convex hs.1 hy ha ht.le (by ring)
      have hj := h.2 hs.1 hy ha ht.le (by ring)
      have hl := (abs_le.mp (P.model x hs.1 _ hm)).1
      rw [show (1-t) • x + t • y - x = t • (y-x) by module, real_inner_smul_right,
        norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hl
      simp only [smul_eq_mul] at hj
      apply le_of_mul_le_mul_left _ ht
      linarith only [hl,hj,mul_nonpos_of_nonneg_of_nonpos ht.le (hs.2 y hy)]
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hl := ge_of_tendsto (ht.mul_const _) he
    exact sub_nonpos.mp (by simpa using hl)
  · rintro ⟨hx,hm⟩
    apply P.stationary_of_min hx
    intro y hy
    simp only [ProjectedLoss.regularized,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact (hm hy).trans (le_add_of_nonneg_right (mul_nonneg P.posρ.le (sq_nonneg _)))

/-- Vanishing jumps upgrade approach to a finite set to point convergence. -/
theorem finite_attraction {E : Type*} [MetricSpace E] {S : Set E} (hs : S.Finite) (x : ℕ → E)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ z ∈ S, dist (x n) z < ε)
    (hj : Tendsto (fun n => dist (x (n+1)) (x n)) atTop (𝓝 0)) :
    ∃ z ∈ S, Tendsto x atTop (𝓝 z) := by
  let D := (fun z : E × E => dist z.1 z.2) '' (S ×ˢ S)
  have hd : (D \ {0}).Finite := ((hs.prod hs).image _).sdiff
  have ho : (D \ {0})ᶜ ∈ 𝓝 (0:ℝ) := hd.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ho
  have he {u v} (hu : u ∈ S) (hv : v ∈ S) (hl : dist u v < r) : u = v := by
    by_contra hn
    have hg : dist u v ∈ Metric.ball (0:ℝ) r := by simpa [Real.dist_eq,abs_of_nonneg dist_nonneg]
    exact hb hg ⟨⟨(u,v),⟨hu,hv⟩,rfl⟩,dist_ne_zero.mpr hn⟩
  have hr' : 0 < r/4 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h _ hr').and (hj.eventually (gt_mem_nhds hr')))
  obtain ⟨z,hz,hz'⟩ := (hN N le_rfl).1
  have ht (n : ℕ) (hn : N ≤ n) : dist (x n) z < r/4 := by
    induction n,hn using Nat.le_induction with
    | base => exact hz'
    | succ n hn ih =>
      obtain ⟨y,hy,hy'⟩ := (hN (n+1) (by omega)).1
      have hm := (hN n hn).2
      have hey : y = z := he hy hz (by
        linarith only [dist_triangle y (x (n+1)) z,dist_triangle (x (n+1)) (x n) z,
          dist_comm y (x (n+1)),hy',hm,ih,hr])
      exact hey ▸ hy'
  refine ⟨z,hz,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop N,h _ (lt_min hε hr')] with n hn hw
  obtain ⟨y,hy,hy'⟩ := hw
  have hey : y = z := he hy hz (by
    linarith only [dist_triangle y (x n) z,dist_comm y (x n),ht n hn,(lt_min_iff.mp hy').2,hr])
  exact hey ▸ (lt_min_iff.mp hy').1

variable {J Ω : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → J} {a b : ℕ → ℝ} {q : ℕ → Ω → H × H}
  {P : ProjectedLoss H} {p : J → ℝ} {fit : H → H} {G Y : H × H → J → H} {B m : ℝ}

/-- Finitely many stationary points suffice, without convexity. -/
theorem Tracking.point_limit (h : Tracking P p fit G Y B m) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (hab : TwoScales a b)
    (hc : Summable fun n => a n^2/b n) (hq : SampleRun X q (projectedPairStep P G Y a b))
    (hx : ∀ ω, (q 0 ω).1 ∈ P.C) (hfin : {x | P.Stationary x}.Finite) :
    ∀ᵐ ω ∂μ, ∃ z, P.Stationary z ∧ Tendsto (fun n => (q n ω).1) atTop (𝓝 z) ∧
      Tendsto (fun n => (q n ω).2) atTop (𝓝 (fit z)) := by
  have hmem : ∀ n ω, (q n ω).1 ∈ P.C := by
    rintro (_|n) ω
    · exact hx _
    · rw [hq.update]; exact (P.nearest _).1
  filter_upwards [h.limit hp hs hab hc hq hx,h.bounded hp hs hab.fast hq hmem] with ω hw hb
  obtain ⟨N,hN⟩ := hb
  obtain ⟨K,hk⟩ := h.bounds N
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (hab.slow.nonneg _),Real.sqrt_zero] using hab.slow.square.tendsto_atTop_zero.sqrt
  have ht := finite_attraction hfin (fun n => (q n ω).1) (by simpa only [dist_eq_norm,mem_ofPred_eq] using hw.2.2)
  have hj (n) : dist (q (n+1) ω).1 (q n ω).1 ≤ K*a n := by
    rw [hq.update,dist_eq_norm]; exact Tracking.move hk hab.slow n _ ⟨hmem n ω,hN n⟩ _
  obtain ⟨z,hz,hl⟩ := ht (squeeze_zero (fun _ => dist_nonneg) hj (by simpa using ha.const_mul K))
  have hv : Tendsto (fun n => fit (q n ω).1) atTop (𝓝 (fit z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => h.lip _ (hmem n ω) _ hz.1) (by
      simpa using (hl.sub_const z).norm.const_mul B)
  refine ⟨z,hz,hl,?_⟩
  simpa only [sub_add_cancel,zero_add] using hw.1.add hv

end
end Lemmata.RL
