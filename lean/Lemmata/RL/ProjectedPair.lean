module

public import Lemmata.RL.Envelope
public import Lemmata.RL.LocalDescent

@[expose] public section

namespace Lemmata.RL
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]

/-- The slow parameter is projected, the fast weight is not. Both directions use the
same observation and the pre-update pair. -/
def projectedPairStep (P : ProjectedLoss H) (G Y : H × H → J → H) (a b : ℕ → ℝ)
    (n : ℕ) (x : H × H) (j : J) : H × H :=
  (P.Γ (x.1 + a n • G x j),x.2 + b n • Y x j)

/-- Pointwise assumptions for a projected slow recursion coupled to unprojected fast
regression. Only local control in the fast argument is required for the slow direction. -/
structure Tracking (P : ProjectedLoss H) (p : J → ℝ) (fit : H → H)
    (G Y : H × H → J → H) (B m : ℝ) : Prop where
  bound : 0 ≤ B
  coercive : 0 < m
  fitted : ∀ θ ∈ P.C, ‖fit θ‖ ≤ B
  lip : ∀ θ ∈ P.C, ∀ u ∈ P.C, ‖fit θ-fit u‖ ≤ B * ‖θ-u‖
  growth : ∀ x : H × H, x.1 ∈ P.C → ∀ j, ‖Y x j‖ ≤ B * (1+‖x.2‖)
  fast : ∀ x : H × H, x.1 ∈ P.C →
    ⟪x.2-fit x.1, ∑ j, p j • Y x j⟫ ≤ -m * ‖x.2-fit x.1‖^2
  slow : ∀ R : ℝ, 0 ≤ R → ∃ K ≥ 0, ∀ x : H × H, x.1 ∈ P.C → ‖x.2‖ ≤ R →
    (∀ j, ‖G x j‖ ≤ K) ∧ ‖(∑ j, p j • G x j) - P.field x.1‖ ≤ K * ‖x.2-fit x.1‖

variable {P : ProjectedLoss H} {p : J → ℝ} {fit : H → H} {G Y : H × H → J → H} {B m : ℝ}

lemma norm_mean_le (hp : IsProbabilityRow p) (g : J → H) {C : ℝ} (h : ∀ j, ‖g j‖ ≤ C) :
    ‖∑ j, p j • g j‖ ≤ C := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ j, p j * C := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp.1 _)]
      exact mul_le_mul_of_nonneg_left (h _) (hp.1 _)
    _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]

lemma rowDot_inner (p : J → ℝ) (v : H) (g : J → H) (c : ℝ) :
    rowDot p (fun j => c * ⟪v,g j⟫) = c * ⟪v,∑ j, p j • g j⟫ := by
  simp only [rowDot,inner_sum,real_inner_smul_right,Finset.mul_sum,mul_left_comm (p _) c]

namespace Tracking

lemma outer (h : Tracking P p fit G Y B m) (hp : IsProbabilityRow p) :
    ∃ R : ℝ, ∀ x : H × H, x.1 ∈ P.C → R ≤ ‖x.2‖^2 → ⟪x.2, ∑ j, p j • Y x j⟫ ≤ 0 := by
  have hm := h.coercive
  have hb := h.bound
  refine ⟨4*(m*B^2 + B^2 + B^4/m)/m,fun x hx hr => ?_⟩
  let y := ∑ j, p j • Y x j
  have hy : ‖y‖ ≤ B*(1+‖x.2‖) := norm_mean_le hp _ (h.growth x hx)
  have he : ‖x.2‖^2 ≤ 2*‖x.2-fit x.1‖^2 + 2*B^2 := by
    have hl := (norm_le_norm_sub_add (x.2) (fit x.1)).trans (add_le_add le_rfl (h.fitted _ hx))
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2,sq_nonneg (‖x.2-fit x.1‖-B)]
  have hf : ⟪fit x.1,y⟫ ≤ B * (B*(1+‖x.2‖)) := (real_inner_le_norm ..).trans
    (mul_le_mul (h.fitted _ hx) hy (norm_nonneg _) hb)
  have hc : B^2 * ‖x.2‖ ≤ m*‖x.2‖^2/4 + B^4/m := by
    field_simp; nlinarith only [sq_nonneg (m*‖x.2‖ - 2*B^2)]
  have hd := h.fast x hx
  rw [inner_sub_left] at hd
  rw [div_le_iff₀ hm] at hr
  unfold y at hf
  linarith only [hf,hc,hd,hr,mul_le_mul_of_nonneg_left he hm.le]

def region (P : ProjectedLoss H) (N : ℕ) (x : H × H) := x.1 ∈ P.C ∧ ‖x.2‖^2 ≤ N

structure Bounds (P : ProjectedLoss H) (p : J → ℝ) (fit : H → H)
    (G Y : H × H → J → H) (N : ℕ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  y : ∀ x, region P N x → ∀ j, ‖Y x j‖ ≤ K
  g : ∀ x, region P N x → ∀ j, ‖G x j‖ ≤ K
  err : ∀ x, region P N x → ‖x.2-fit x.1‖ ≤ K
  gap : ∀ x, region P N x → ‖x.1-P.prox x.1‖ ≤ K
  bias : ∀ x, region P N x → ‖(∑ j, p j • G x j) - P.field x.1‖ ≤ K * ‖x.2-fit x.1‖

lemma bounds (h : Tracking P p fit G Y B m) (N : ℕ) : ∃ K, Bounds P p fit G Y N K := by
  obtain ⟨L,hL,hs⟩ := h.slow (N+1) (by positivity)
  obtain ⟨A,hA⟩ := P.compact.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hi {x : H × H} (hx : region P N x) : ‖x.2‖ ≤ N+1 := by
    nlinarith only [hx.2,sq_nonneg (‖x.2‖-1/2)]
  let K := max (max L (2*A)) (max (N+1+B) (B*(1+(N+1))))
  have hl : L ≤ K := le_max_of_le_left (le_max_left ..)
  refine ⟨K,hL.trans hl,fun x hx j => ?_,fun x hx j => ((hs x hx.1 (hi hx)).1 j).trans hl,
    fun x hx => ?_, fun x hx => ?_,fun x hx => (hs x hx.1 (hi hx)).2.trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩
  · exact (h.growth x hx.1 j).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (hi hx)) h.bound).trans
      (le_max_of_le_right (le_max_right ..)))
  · exact (norm_sub_le ..).trans ((add_le_add (hi hx) (h.fitted _ hx.1)).trans
      (le_max_of_le_right (le_max_left ..)))
  · have hh : ‖x.1-P.prox x.1‖ ≤ 2*A := by
      rw [two_mul]; exact (norm_sub_le ..).trans (add_le_add (hA _ hx.1) (hA _ (P.mem _)))
    exact hh.trans (le_max_of_le_left (le_max_right ..))

variable {Ω : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → J} {a b : ℕ → ℝ}
  {q : ℕ → Ω → H × H}

/-- The unprojected fast weights stay bounded almost surely, by a random bound. -/
theorem bounded (h : Tracking P p fit G Y B m) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (hb : RobbinsMonro b)
    (hq : SampleRun X q (projectedPairStep P G Y a b)) (hx : ∀ n ω, (q n ω).1 ∈ P.C) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n, ‖(q n ω).2‖^2 ≤ N := by
  obtain ⟨R,hR⟩ := h.outer hp
  let C := 1+2*B^2
  have hy (x : H × H) (hx : x.1 ∈ P.C) (j) : ‖Y x j‖^2 ≤ 2*B^2 * (1+‖x.2‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (h.growth x hx j) 2).trans
    nlinarith only [sq_nonneg (B-B*‖x.2‖)]
  apply hq.bounded hp hs (fun x => x.1 ∈ P.C) hx (fun x => ‖x.2‖^2) (fun _ => sq_nonneg _)
    (fun x j => 2 * ⟪x.2,Y x j⟫) hb (B := C) (R := R) (by unfold C; positivity)
  · intro x hx j
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold C
    nlinarith only [hy x hx j,sq_nonneg (‖x.2‖-‖Y x j‖),abs_real_inner_le_norm x.2 (Y x j)]
  · intro x hx hr
    rw [rowDot_inner]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hR x hx hr)
  · intro n x hx j
    simp only [projectedPairStep,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold C
    linarith only [mul_le_mul_of_nonneg_left (hy x hx j) (sq_nonneg (b n)),sq_nonneg (b n),sq_nonneg (b n*‖x.2‖)]

end Tracking
end
end Lemmata.RL
