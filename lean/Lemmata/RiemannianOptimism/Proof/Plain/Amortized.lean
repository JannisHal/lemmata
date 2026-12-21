module

public import Lemmata.RiemannianOptimism.Proof.Plain.Averages

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian Finset

noncomputable section Amortized

private theorem weighted_cauchy {w d : ℕ → ℝ} (hw : ∀ i, 1 ≤ w i) (n : ℕ) :
    (∑ i ∈ range n, d i)^2 ≤ (∑ i ∈ range n, w i * (d i)^2) * ∑ i ∈ range n, (w i)⁻¹ := by
  have h (i : ℕ) : 0 < w i := zero_lt_one.trans_le (hw i)
  have he (i : ℕ) : Real.sqrt (w i) * d i * (Real.sqrt (w i))⁻¹ = d i := by
    rw [mul_right_comm,mul_inv_cancel₀ (Real.sqrt_pos.mpr (h i)).ne',one_mul]
  have hs (i : ℕ) := Real.sq_sqrt (h i).le
  simpa only [he,mul_pow,inv_pow,hs] using sum_mul_sq_le_sq_mul_sq (range n)
    (fun i => Real.sqrt (w i) * d i) (fun i => (Real.sqrt (w i))⁻¹)

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
  {G : Game T S} {X : Set M} {Y : Set N} {p x : M} {q y : N} {μ R : ℝ}
  {c Δ w : ℕ → ℝ}

/-- The progress in the comparison pays for the **squares** of the
observed radii, with the very same weights as in the comparison. -/
theorem weighted_radii [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (s : Schedule G.L μ c Δ w)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (n : ℕ) : (
    let r := G.observed c x y
    let A := dist x p^2+dist y q^2
    (∑ i ∈ range n, w i * (r i)^2) ≤ 32*w 0*A ∧
      (∑ i ∈ range n, r i)^2 ≤ 32*w 0*A * ∑ i ∈ range n, (w i)⁻¹) := by
  intro r A
  have hL := h.pos
  have hw (i : ℕ) : 0 ≤ w i := zero_le_one.trans (s.lower i)
  have H := comparison_credit h s h₀ n h.saddle.1 h.saddle.2.1
  have hh : G.L/16 * (∑ i ∈ range n, w i * (r i)^2) ≤ 2*G.L*(w 0*A) := by
    refine le_trans ?_ (H.trans (mul_le_mul_of_nonneg_left (sub_le_self _
      (mul_nonneg (hw n) (by unfold energy; positivity))) (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have e := (h.valid s h₀ i).2
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (saddle_gap_nonneg h.saddle e.left e.right)) (hw i)
  have hb : (∑ i ∈ range n, w i * (r i)^2) ≤ 32*w 0*A := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [hh]
  exact ⟨hb,(weighted_cauchy s.lower n).trans (mul_le_mul_of_nonneg_right hb
    (sum_nonneg fun i _ => inv_nonneg.mpr (hw i)))⟩

/-- Convert any bound on the cumulative radius into a charge. -/
theorem radius_charge [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (s : Schedule G.L μ c Δ w)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (n : ℕ) {C B : ℝ} (hc : 1 ≤ C) (hC : ∀ i < n, c i ≤ C)
    (hB : 0 ≤ B) (hd : ∑ i ∈ range n, G.observed c x y i ≤ B*R) : (
    let Z := zeta G.κ R
    ((G.run c x y n).cost : ℝ) ≤ 6*n + (5*n + 12*B*Z)*logFactor Z C) := by
  intro Z
  let H := logFactor Z C
  let d := G.observed c x y
  let k := Real.sqrt (-G.κ)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have ht : 0 ≤ H := logFactor_nonneg (one_le_zeta G.κ h.rad.le) hc
  have hb : (∑ i ∈ range n, d i)*k ≤ B*Z := by
    refine (mul_le_mul_of_nonneg_right hd hk).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_zeta G.κ h.rad.le) hB
  rw [exact_cost,Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ range n, (6+(5+12*d i*k)*H) := by
      refine sum_le_sum fun i hi => ?_
      push_cast
      exact (budget_bound h.pos h.neg (G.nonneg h.pos _ _) (h.valid s h₀ i).2.small (s.one i)
        (hC i (mem_range.mp hi))).2
    _ = 6*n + (5*n + 12*(∑ i ∈ range n, d i)*k)*H := by
      rw [sum_add_distrib,← sum_mul,sum_add_distrib,← sum_mul,← mul_sum]
      simp only [sum_const,card_range,nsmul_eq_mul]; ring
    _ ≤ _ := by unfold H at *; linarith only [mul_le_mul_of_nonneg_right hb ht]

/-- **Corollary 6, convex amortization.** Only the square root of the
horizon multiplies the curvature factor, up to the displayed logarithm. -/
theorem convex_cost [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y 0 p q R) (h₀ : dist x p^2+dist y q^2 ≤ R^2) (n : ℕ) : (
    let Z := zeta G.κ R
    (∑ i ∈ range n, G.observed convex x y i) ≤ 8*Real.sqrt n*R ∧
      ((G.run convex x y n).cost : ℝ) ≤ 6*n + (5*n + 96*Real.sqrt n*Z)*logFactor Z (2*((n:ℝ)+1)^2)) := by
  intro Z
  have s := convex_spec G.L
  have hW : (∑ i ∈ range n, (weight i)⁻¹) ≤ n := by
    simpa using sum_le_sum (s := range n) fun i _ => inv_le_one_of_one_le₀ (s.lower i)
  have hr := h.rad
  have hd : (∑ i ∈ range n, G.observed convex x y i) ≤ 8*Real.sqrt n*R := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    refine (weighted_radii h s h₀ n).2.trans ?_
    rw [show weight 0 = 2 by norm_num [weight],mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 32*2*(dist x p^2+dist y q^2))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) n)]
  have hc : 1 ≤ 2*((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have H := radius_charge h s h₀ n hc (fun i hi => by
    have he : (i:ℝ)+2 ≤ (n:ℝ)+1 := by exact_mod_cast (show i+2 ≤ n+1 by omega)
    unfold convex; gcongr) (by positivity) hd
  exact ⟨hd,by convert H using 1; ring⟩

end Amortized
end Lemmata.RiemannianOptimism.Plain
