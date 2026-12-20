module

public import Lemmata.RiemannianOptimism.Proof.ProjectedProx

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian Filter Topology
open scoped RealInnerProductSpace

noncomputable section LocalGD

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- Plain gradient descent. Neither the set on which we prove the local estimates
nor an exact solution enters this recursion. -/
def gd [HasExpMap M T] (g : ∀ x, T x) (K : ℝ) (x : M) : ℕ → M
  | 0 => x
  | n+1 =>
    let y := gd g K x n
    expMap y (-(K⁻¹ • g y))

variable {X : Set M} {F : M → ℝ} {g : ∀ x, T x} {x : M} {K B : ℝ}

private theorem barrier (hc : StronglyGConvexOn X F g 1) (hx : x ∈ X)
    (hb : 2*‖g x‖ ≤ B) {z : M} (hz : z ∈ X) (hd : B ≤ dist z x) : F x ≤ F z := by
  have h := hc x hx z hz
  have hi := real_inner_le_norm (-g x) (logMap x z)
  rw [inner_neg_left,norm_neg,norm_logMap] at hi
  rw [dist_comm] at hd
  nlinarith only [h,hi,mul_le_mul_of_nonneg_right (hb.trans hd) (dist_nonneg (x := x) (y := z))]

/-- A trial cannot leave the ball: the first crossing would strictly decrease
the objective, contradicting the lower model at the starting point. -/
private theorem inside (hc : StronglyGConvexOn X F g 1)
    (hs : GSmoothOn (Metric.closedBall x B) F g K) (hK : 1 ≤ K)
    (hb : 2*‖g x‖ ≤ B) (hX : Metric.closedBall x B ⊆ X) {y z : M}
    (hy : dist y x < B) (hf : F y ≤ F x) (hstep : logMap y z = -(K⁻¹ • g y)) :
    dist z x < B ∧ F z ≤ F x := by
  have hk := zero_lt_one.trans_le hK
  have hmem := Metric.mem_closedBall.mpr hy.le
  have hd : dist z x < B := by
    by_contra! h
    have H : ContinuousOn (fun t => dist (geodesic y z t) x) (Set.Icc (0:ℝ) 1) :=
      (continuous_id.dist (continuous_const (y := x))).comp_continuousOn (continuousOn_geodesic y z)
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one H
      (show B ∈ Set.Icc (dist (geodesic y z 0) x) (dist (geodesic y z 1) x) by
        rw [geodesic_zero,geodesic_one]; exact ⟨hy.le,h⟩)
    change dist (geodesic y z t) x = B at he
    have ht₀ := ht.1.lt_of_ne (by rintro rfl; rw [geodesic_zero] at he; exact hy.ne he)
    have hg : g y ≠ 0 := by
      intro hz
      have hd' : dist y z = 0 := by rw [← norm_logMap,hstep,hz,smul_zero,neg_zero,norm_zero]
      rw [dist_eq_zero.mp hd'] at hy
      exact not_lt.mpr h hy
    have hlog : logMap y (geodesic y z t) = -((t*K⁻¹) • g y) := by
      rw [logMap_geodesic y z ht,hstep,smul_neg,smul_smul]
    have hm := Metric.mem_closedBall.mpr he.le
    have hs' := hs.gradient_step hmem hm hlog
    rw [show K*(t*K⁻¹) = t by field_simp] at hs'
    have hpos : 0 < t*K⁻¹*(1-t/2)*‖g y‖^2 :=
      mul_pos (mul_pos (by positivity) (by linarith only [ht.2])) (pow_pos (norm_pos_iff.mpr hg) 2)
    have H' := barrier hc (hX (Metric.mem_closedBall_self (dist_nonneg.trans hy.le))) hb (hX hm) he.ge
    linarith only [H',hf,hs',hpos]
  exact ⟨hd,(Lemmata.RiemannianGD.step_descent hs hmem (Metric.mem_closedBall.mpr hd.le)
    (inv_pos.mpr hk).le (by rw [mul_inv_cancel₀ hk.ne']; norm_num) hstep).trans hf⟩

/-- A ball of radius twice the initial gradient norm suffices after normalizing
the strong modulus to one. The gap bound is against every point of `X`. -/
theorem gd_rate [HasExpMap M T] {X : Set M} {F : M → ℝ} {g : ∀ x, T x} {x : M} {K B : ℝ}
    (hc : StronglyGConvexOn X F g 1) (hs : GSmoothOn (Metric.closedBall x B) F g K)
    (hK : 1 ≤ K) (hb : 2*‖g x‖ ≤ B) (hX : Metric.closedBall x B ⊆ X) (n : ℕ) : (
    let u := gd g K x n
    u ∈ Metric.closedBall x B ∧ F u ≤ F x ∧
      (∀ z ∈ X, F u - F z ≤ (1-K⁻¹)^n * (‖g x‖^2/2)) ∧
      ‖g u‖^2 ≤ K*(1-K⁻¹)^n*‖g x‖^2) := by
  have hk := zero_lt_one.trans_le hK
  have hB := (show 0 ≤ 2*‖g x‖ by positivity).trans hb
  let u := gd g K x
  have step (i : ℕ) : logMap (u i) (u (i+1)) = -(K⁻¹ • g (u i)) := logMap_expMap _ _
  have inv (i : ℕ) : u i ∈ Metric.closedBall x B ∧ F (u i) ≤ F x := by
    rcases hB.eq_or_lt with h|h
    · have hzero : g x = 0 := norm_eq_zero.mp (by linarith only [hb,h,norm_nonneg (g x)])
      have he : u i = x := by
        induction i with
        | zero => rfl
        | succ i ih =>
          change expMap (u i) (-(K⁻¹ • g (u i))) = x
          rw [ih,hzero,smul_zero,neg_zero,expMap_zero]
      rw [he]; exact ⟨Metric.mem_closedBall_self hB,le_rfl⟩
    · suffices H : dist (u i) x < B ∧ F (u i) ≤ F x from ⟨Metric.mem_closedBall.mpr H.1.le,H.2⟩
      induction i with
      | zero => exact ⟨by change dist x x < B; rwa [dist_self],le_rfl⟩
      | succ i ih => exact inside hc hs hK hb hX ih.1 ih.2 (step i)
  have descent (i : ℕ) : ‖g (u i)‖^2 ≤ 2*K*(F (u i)-F (u (i+1))) := by
    have h := hs.gradient_step (inv i).1 (inv (i+1)).1 (step i)
    rw [mul_inv_cancel₀ hk.ne'] at h
    field_simp at h
    linarith only [h]
  have hq := sub_nonneg.mpr (inv_le_one_of_one_le₀ hK)
  have bound (z : M) (hz : z ∈ X) : F (u n) - F z ≤ (1-K⁻¹)^n*(‖g x‖^2/2) := by
    induction n with
    | zero =>
      have hx : x ∈ X := hX (inv 0).1
      change F x - F z ≤ _
      simpa only [pow_zero,one_mul,mul_one] using hc.sub_le_norm_sq zero_lt_one hx hz
    | succ i ih =>
      have h := hc.sub_le_norm_sq zero_lt_one (hX (inv i).1) hz
      rw [pow_succ',mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hq)
      field_simp
      linarith only [h,descent i]
  refine ⟨(inv n).1,(inv n).2,bound, (descent n).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (bound _ (hX (inv (n+1)).1)) (by positivity : 0 ≤ 2*K)).trans_eq (by ring)

/-- Completeness alone gives an exact minimizer in the ball, even if `X`
is neither closed nor bounded. No compactness or prior minimizer is used. -/
theorem gd_limit [CompleteSpace M] [HasExpMap M T] {X : Set M} {F : M → ℝ} {g : ∀ x, T x}
    {x : M} {K B : ℝ} (hc : StronglyGConvexOn X F g 1) (hs : GSmoothOn (Metric.closedBall x B) F g K)
    (hK : 1 ≤ K) (hb : 2*‖g x‖ ≤ B) (hX : Metric.closedBall x B ⊆ X) :
    ∃ p ∈ X, Tendsto (gd g K x) atTop (𝓝 p) ∧ dist p x ≤ ‖g x‖ ∧ ∀ z ∈ X, F p ≤ F z := by
  let u := gd g K x
  have hk := zero_lt_one.trans_le hK
  have rate := gd_rate hc hs hK hb hX
  have hm (n : ℕ) : u n ∈ X := hX (rate n).1
  have hq := sub_nonneg.mpr (inv_le_one_of_one_le₀ hK)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq (sub_lt_self _ (inv_pos.mpr hk))
  have hg : Tendsto (fun n => ‖g (u n)‖) atTop (𝓝 0) := by
    have H : Tendsto (fun n => ‖g (u n)‖^2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => (rate n).2.2.2) ?_
      simpa only [mul_zero,zero_mul] using (ht.const_mul K).mul_const (‖g x‖^2)
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H.sqrt
  have hd (i j : ℕ) : dist (u i) (u j) ≤ ‖g (u j)‖ + ‖g (u i)‖ := by
    have h := (hc.mul_dist_le_norm (hm i) (hm j)).trans (norm_sub_le _ _)
    rwa [one_mul,norm_transport] at h
  have hC : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨N,fun m hm n hn => (hd m n).trans_lt (by linarith only [hN m hm,hN n hn])⟩
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hC
  have hpX := hX (Metric.isClosed_closedBall.mem_of_tendsto hp (Eventually.of_forall fun n => (rate n).1))
  have hd₀ := le_of_tendsto_of_tendsto (hp.dist (tendsto_const_nhds (x := u 0)))
    (hg.const_add ‖g (u 0)‖) (Eventually.of_forall fun i => hd i 0)
  rw [add_zero] at hd₀
  refine ⟨p,hpX,hp,hd₀,fun z hz => ?_⟩
  have hdist : Tendsto (fun n => dist p (u n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := p)).dist hp
  have H := (hdist.const_mul ‖g p‖).add (ht.mul_const (‖g x‖^2/2))
  have hle : F p - F z ≤ ‖g p‖*0+0*(‖g x‖^2/2) := by
    apply ge_of_tendsto H
    filter_upwards with n
    have hi := real_inner_le_norm (-g p) (logMap p (u n))
    rw [inner_neg_left,norm_neg,norm_logMap] at hi
    change F p - F z ≤ ‖g p‖ * dist p (u n) + (1-K⁻¹)^n * (‖g x‖^2/2)
    have he : F (u n) - F z ≤ _ := (rate n).2.2.1 z hz
    linarith only [hi,hc.gConvexOn zero_le_one p hpX _ (hm n),he]
  linarith only [hle]

end LocalGD
end Lemmata.RiemannianOptimism.Plain
