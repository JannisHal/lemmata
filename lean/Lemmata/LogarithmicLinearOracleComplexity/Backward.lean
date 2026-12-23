module
public import Lemmata.LogarithmicLinearOracleComplexity.Ellipsoid

/-! Appendix A. In unit-ball coordinates at step t the two covectors
are Aₜ^(1/2)eₜ and Aₜ^(1/2)ℓ. This removes matrix square roots from the
local recursion. -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set Real
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def multiplier (e l : K) := max 0 (⟪e,l⟫ / ⟪e,e⟫)

/-- Single-cut duality, including the inactive constraint and zero slope. -/
theorem backwardStep (e l : K) (he : e ≠ 0) {a : ℝ}
    (h : ∀ v : K, ‖v‖ ≤ 1 → ⟪e,v⟫ ≤ 0 → a + ⟪l,v⟫ ≤ 1)
    {v : K} (hv : ‖v‖ ≤ 1) : a + ⟪l,v⟫ + multiplier e l * (-⟪e,v⟫) ≤ 1 := by
  let m := multiplier e l
  let u := l - m • e
  have hp : 0 < ⟪e,e⟫ := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he)
  have kkt : ⟪e,u⟫ ≤ 0 ∧ m * ⟪e,u⟫ = 0 := by
    unfold u m multiplier
    rw [inner_sub_right, real_inner_smul_right]
    rcases le_total ⟪e,l⟫ 0 with hneg|hpos
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hneg hp.le)]
      simp [hneg]
    · rw [max_eq_right (div_nonneg hpos hp.le), div_mul_cancel₀ _ hp.ne']
      simp
  let w := radial 1 u
  have hw : ⟪e,w⟫ ≤ 0 ∧ m * ⟪e,w⟫ = 0 := by
    unfold w radial
    rw [real_inner_smul_right, mul_left_comm m]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by positivity) kkt.1, by rw [kkt.2, mul_zero]⟩
  have hmax := h w (radial_norm zero_le_one u) hw.1
  have eq : ⟪u,w⟫ = ‖u‖ := by rw [real_inner_comm]; simpa [w] using radial_inner 1 u
  have hle : ⟪u,v⟫ ≤ ‖u‖ :=
    (real_inner_le_norm u v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have split (b : K) : ⟪u,b⟫ = ⟪l,b⟫ - m*⟪e,b⟫ := by
    rw [show u = l-m • e from rfl, inner_sub_left, real_inner_smul_left]
  change a + ⟪l,v⟫ + m * (-⟪e,v⟫) ≤ 1
  linarith [split v, split w, hw.2]

namespace Cuts
variable {c : Cuts ℕ E} {T : ℕ} {Q : ℕ → Set (E × E)}

/-- Coordinate description of forward cuts. The inclusion concerns the
retained half only. -/
structure Charts (c : Cuts ℕ E) (Q : ℕ → Set (E × E)) (T : ℕ) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  chart : ℕ → K → E × E
  e : ℕ → K
  indices : c.T = Finset.range T
  nonzero : ∀ i < T, e i ≠ 0
  onto : ∀ i < T, ∀ u ∈ Q i, ∃ v, ‖v‖ ≤ 1 ∧ chart i v = u
  slack : ∀ i < T, ∀ v, c.slack i (chart i v).1 (chart i v).2 = -⟪e i,v⟫
  half : ∀ i < T, ∀ v, ‖v‖ ≤ 1 → ⟪e i,v⟫ ≤ 0 → chart i v ∈ Q (i+1)

namespace Charts
variable (a : Charts c Q T K)

/-- The affine functional after processing indices T-1,...,i.
Subtracting the prefix makes the reverse recurrence a sum_range_succ. -/
def current (c : Cuts ℕ E) (H : E × E → ℝ) (w : ℕ → ℝ) (i : ℕ) (u : E × E) :=
  H u + c.total w u - ∑ j ∈ Finset.range i, w j * c.slack j u.1 u.2

structure Pass (H : E × E → ℝ) where
  w : ℕ → ℝ
  slope : ℕ → K
  intercept : ℕ → ℝ
  update : ∀ i < T, w i = multiplier (a.e i) (slope i)
  affine : ∀ i < T, ∀ v, current c H w (i+1) (a.chart i v) = intercept i + ⟪slope i,v⟫
  terminal : ∀ u ∈ Q T, H u ≤ 1

variable {a} {H : E × E → ℝ}

theorem Pass.bound (b : a.Pass H) : ∀ u ∈ Q 0, H u + c.total b.w u ≤ 1 := by
  have recBound (i : ℕ) (hi : i ≤ T) : ∀ u ∈ Q i, current c H b.w i u ≤ 1 := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro u hu
      simpa [current, total, a.indices] using b.terminal u hu
    | of_succ i hi ih =>
      intro u hu
      obtain ⟨v,hv,rfl⟩ := a.onto i hi u hu
      have h (x : K) (hx : ‖x‖ ≤ 1) (he : ⟪a.e i,x⟫ ≤ 0) :
          b.intercept i + ⟪b.slope i,x⟫ ≤ 1 :=
        (b.affine i hi x).symm.trans_le (ih _ (a.half i hi x hx he))
      have hstep := backwardStep (a.e i) (b.slope i) (a.nonzero i hi) h hv
      rw [← b.update i hi, ← b.affine i hi v, ← a.slack i hi v] at hstep
      unfold current at *
      rw [Finset.sum_range_succ] at hstep
      linarith
  simpa [current] using recBound 0 (Nat.zero_le T)

theorem Pass.nonneg (b : a.Pass H) (i : ℕ) (hi : i ∈ c.T) : 0 ≤ b.w i := by
  rw [b.update i (by simpa [a.indices] using hi)]
  exact le_max_left _ _

end Charts

/-- Decrease in log-volume for one central ellipsoid update. The factors
are the longitudinal radius and squared transverse radius. -/
theorem logDecrease {n : ℝ} (hn : 1 < n) :
    log (n/(n+1)) + (n-1)/2 * log (n^2/(n^2-1)) ≤ -1/(2*(n+1)) := by
  have hn' : 0 < n := by linarith
  have hs : 0 < n^2-1 := by nlinarith
  refine (add_le_add (log_le_sub_one_of_pos (by positivity))
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity))
      (show 0 ≤ (n-1)/2 by linarith))).trans ?_
  apply le_of_eq
  field_simp
  ring

/-- Only geometric facts about semiaxes are needed here. V is log-volume,
w is the initial width when the final width has been normalized to one. -/
theorem initialWidth {n w : ℝ} (hn : 1 < n) (hw : 0 < w) (V : ℕ → ℝ)
    (step : ∀ i < T, V (i+1) - V i =
      log (n/(n+1)) + (n-1)/2 * log (n^2/(n^2-1)))
    (shortest : V 0 - V T ≤ n * log w) :
    exp ((T:ℝ)/(2*n*(n+1))) ≤ w := by
  have ht (i : ℕ) (hi : i ≤ T) : V i - V 0 ≤ i * (-1/(2*(n+1))) := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [ih (by omega), step i hi, logDecrease hn]
  rw [← log_le_log_iff (exp_pos _) hw, log_exp]
  have hn' : 0 < n := by linarith
  have h : (T:ℝ) * (1/(2*(n+1))) ≤ n * log w := by
    have := ht T le_rfl
    rw [neg_div, mul_neg] at this
    linarith
  apply le_of_mul_le_mul_left _ hn'
  exact le_trans (le_of_eq (by field_simp)) h
end Cuts
end Lemmata.LogarithmicLinearOracleComplexity
