module

public import Lemmata.RL.ProjectedField
public import Lemmata.RL.Descent

@[expose] public section

namespace Lemmata.RL
open Filter Set Function
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A compact constrained objective with a two-sided quadratic model. `field` is the
negative half-gradient. Only values and models on the feasible set are used. -/
structure ProjectedLoss (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  C : Set H
  ne : C.Nonempty
  compact : IsCompact C
  convex : Convex ℝ C
  Γ : H → H
  nearest : NearestMap C Γ
  J : H → ℝ
  nonneg : ∀ x ∈ C, 0 ≤ J x
  continuous : ContinuousOn J C
  field : H → H
  L : ℝ
  pos : 0 ≤ L
  model : ∀ x ∈ C, ∀ y ∈ C, |J y - J x + 2 * ⟪field x,y-x⟫| ≤ L * ‖y-x‖^2

namespace ProjectedLoss
variable (P : ProjectedLoss H)

def Stationary (x : H) : Prop := x ∈ P.C ∧ ∀ u ∈ P.C, ⟪P.field x,u-x⟫ ≤ 0

def ρ := P.L + 2
lemma posρ : 0 < P.ρ := by unfold ρ; linarith [P.pos]

def regularized (x u : H) := P.J u + P.ρ * ‖u-x‖^2

lemma attained (x : H) : ∃ z ∈ P.C, IsMinOn (P.regularized x) P.C z :=
  P.compact.exists_isMinOn P.ne (P.continuous.add (by fun_prop))

def prox (x : H) := (P.attained x).choose
def envelope (x : H) := P.regularized x (P.prox x)
lemma mem (x : H) : P.prox x ∈ P.C := (P.attained x).choose_spec.1
lemma minimal (x : H) : IsMinOn (P.regularized x) P.C (P.prox x) := (P.attained x).choose_spec.2

lemma envelope_nonneg (x : H) : 0 ≤ P.envelope x :=
  add_nonneg (P.nonneg _ (P.mem _)) (mul_nonneg P.posρ.le (sq_nonneg _))

/-- The gap to a regularized minimizer controls the directional descent. -/
theorem slope_bound {x : H} (hx : x ∈ P.C) :
    ⟪x-P.prox x,P.field x⟫ ≤ -‖x-P.prox x‖^2 := by
  have hm : P.J (P.prox x) + (P.L+2) * ‖P.prox x-x‖^2 ≤ P.J x + (P.L+2) * ‖x-x‖^2 := P.minimal x hx
  rw [sub_self,norm_zero, norm_sub_rev (P.prox x)] at hm
  have hl := (abs_le.mp (P.model x hx _ (P.mem x))).1
  rw [norm_sub_rev (P.prox x),← neg_sub x, inner_neg_right,real_inner_comm] at hl
  linarith only [hm,hl]

lemma stationary_of_min {x : H} (hx : x ∈ P.C) (h : IsMinOn (P.regularized x) P.C x) :
    P.Stationary x := by
  refine ⟨hx,fun y hy => ?_⟩
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * ⟪P.field x,y-x⟫ ≤ t * ((P.L+P.ρ) * ‖y-x‖^2) := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t (ht : 0 < t) ht'
    have htC : x + t • (y-x) ∈ P.C := by
      rw [show x + t • (y-x) = (1-t) • x + t • y by module]
      exact P.convex hx hy (sub_nonneg.mpr ht'.le) ht.le (by ring)
    have hm : P.regularized x x ≤ P.regularized x (x + t • (y-x)) := h htC
    have hb := (abs_le.mp (P.model x hx _ htC)).2
    simp only [regularized,sub_self,norm_zero,add_sub_cancel_left,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hm hb
    apply le_of_mul_le_mul_left _ ht
    linarith only [hm,hb]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl := ge_of_tendsto (ht.mul_const _) he
  linarith only [hl]

theorem prox_stationary {x : H} (hx : x ∈ P.C) : P.prox x = x ↔ P.Stationary x := by
  refine ⟨fun h => P.stationary_of_min hx (by have hm := P.minimal x; rwa [h] at hm),fun h => ?_⟩
  have hs := P.slope_bound hx
  have hh := h.2 _ (P.mem x)
  rw [← neg_sub x, inner_neg_right,real_inner_comm] at hh
  by_contra hn
  linarith only [hs,hh,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn)))]

lemma project_le (u : H) {z : H} (hz : z ∈ P.C) : ‖P.Γ u - z‖ ≤ ‖u - z‖ := by
  have h := P.nearest u
  have : Nonempty P.C := ⟨⟨_,hz⟩⟩
  have hn := (norm_eq_iInf_iff_real_inner_le_zero P.convex h.1 (u := u)).mp (le_antisymm
    (le_ciInf fun w => h.2 _ w.property) (ciInf_le ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩
      (⟨_,h.1⟩ : P.C))) z hz
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_rev (P.Γ u),
    show u-z = (u-P.Γ u) - (z-P.Γ u) by abel,norm_sub_sq_real (u-P.Γ u)]
  linarith only [hn,sq_nonneg ‖u-P.Γ u‖]

/-- Compare the projected step with the old proximal point. In particular there is no
claim that the conditional expectation commutes with the projection. -/
theorem envelope_step (x g : H) (a : ℝ) :
    P.envelope (P.Γ (x + a • g)) ≤ P.envelope x + 2*P.ρ*a*⟪x-P.prox x,g⟫ + P.ρ*a^2*‖g‖^2 := by
  apply (P.minimal _ (P.mem x)).trans
  unfold envelope regularized
  have h := P.project_le (x+a • g) (P.mem x)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) P.posρ.le
  rw [add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
  rw [norm_sub_rev (P.prox x),norm_sub_rev (P.prox x)]
  linarith only [he]

/-- Compactness turns a small displacement into proximity to some stationary point.
No continuity of the chosen minimizer or uniqueness of stationary points is postulated. -/
lemma small_gap {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ P.C, ‖x-P.prox x‖^2 < δ →
    ∃ z, P.Stationary z ∧ ‖x-z‖ < ε := by
  by_contra! h
  choose x hx hd hn using fun n : ℕ => h (1/(n+1:ℝ)) (by positivity)
  obtain ⟨y,hy,φ,hφ,ht⟩ := P.compact.tendsto_subseq hx
  have hg : Tendsto (fun n => ‖x n-P.prox (x n)‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => P.prox (x (φ n))) atTop (𝓝 y) := by
    apply ht.congr_dist
    simpa only [Function.comp_def,dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      (hg.comp hφ.tendsto_atTop).sqrt
  have hm := P.continuous y hy |>.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hu,Eventually.of_forall (fun n => P.mem _)⟩)
  have hs : P.Stationary y := by
    apply P.stationary_of_min hy
    intro z hz
    have h₁ := hm.add (((hu.sub ht).norm.pow 2).const_mul P.ρ)
    have h₂ := (tendsto_const_nhds (x := P.J z)).add
      ((((tendsto_const_nhds (x := z)).sub ht).norm.pow 2).const_mul P.ρ)
    exact le_of_tendsto_of_tendsto' h₁ h₂ (fun n => P.minimal _ hz)
  obtain ⟨n,hε'⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  rw [dist_eq_norm] at hε'
  exact hε'.not_ge (hn (φ n) y hs)

/-- A finite sum of residual costs gives attraction on the slow clock, rather than only
along a subsequence. The bound on motion is required on the path under consideration. -/
theorem approach {a : ℕ → ℝ} (ha : RobbinsMonro a) (x : ℕ → H) (hx : ∀ n, x n ∈ P.C)
    {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ n, ‖x (n+1)-x n‖ ≤ B * a n)
    (hs : Summable fun n => a n * ‖x n-P.prox (x n)‖^2) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ y, P.Stationary y ∧ ‖x n-y‖ < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := P.small_gap (half_pos hε)
  have tri (u v w : H) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by simpa only [dist_eq_norm] using dist_triangle u v w
  let g := fun n => ‖x n-P.prox (x n)‖^2
  let S := fun n => ∑ i ∈ Finset.range n, a i * g i
  let T := ∑' i, a i * g i
  have ht : Tendsto S atTop (𝓝 T) := hs.hasSum.tendsto_sum_nat
  have hl (n) : S n ≤ T := hs.sum_le_tsum _ (fun i _ => mul_nonneg (ha.nonneg _) (sq_nonneg _))
  have hv : Tendsto (fun n => B * (T-S n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := T)).sub ht).const_mul B
  filter_upwards [hv.eventually (gt_mem_nhds (mul_pos hδ (half_pos hε)))] with n hn
  have hex : ∃ k : ℕ, g (n+k) < δ := by
    by_contra! h
    apply (not_summable_iff_tendsto_nat_atTop_of_nonneg ha.nonneg).mpr ha.divergent
    apply (hs.mul_left δ⁻¹).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop n] with i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Real.norm_eq_abs,abs_of_nonneg (ha.nonneg _),le_inv_mul_iff₀ hδ,mul_comm]
    exact mul_le_mul_of_nonneg_left (h _) (ha.nonneg _)
  classical
  let m := Nat.find hex
  have hb (j) (hj : j ≤ m) : δ * ‖x n-x (n+j)‖ ≤ B * (S (n+j)-S n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hg := le_of_not_gt (Nat.find_min hex (show j < Nat.find hex from hj))
      have he : S (n+j.succ) = S (n+j) + a (n+j) * g (n+j) := Finset.sum_range_succ ..
      have hm := mul_le_mul_of_nonneg_left (tri (x n) (x (n+j)) (x (n+j.succ))) hδ.le
      rw [norm_sub_rev (x (n+j))] at hm
      rw [he]
      simp only [Nat.add_succ] at hm ⊢
      linarith only [hm,ih (by omega),mul_le_mul_of_nonneg_left (hstep (n+j)) hδ.le,
        mul_le_mul_of_nonneg_left hg (mul_nonneg hB (ha.nonneg (n+j)))]
  obtain ⟨y,hy,hdist⟩ := hd _ (hx (n+m)) (Nat.find_spec hex)
  have hd' : ‖x n-x (n+m)‖ < ε/2 := by
    apply lt_of_mul_lt_mul_left _ hδ.le
    exact (hb m le_rfl).trans_lt ((mul_le_mul_of_nonneg_left (sub_le_sub (hl _) le_rfl) hB).trans_lt hn)
  exact ⟨y,hy,(tri _ (x (n+m)) _).trans_lt (by linarith only [hd',hdist])⟩

end ProjectedLoss
end
end Lemmata.RL
