module

public import Lemmata.RiemannianOptimism.Proof.Plain.Last
public import Lemmata.RiemannianOptimism.Proof.Plain.Amortized

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian Finset

noncomputable section Shrink

/-- Sum the inverse comparison weights, not the square roots of the
energy bounds. This saves a square root of the condition number. -/
private theorem inverse_sum {L μ : ℝ} (hμ : 0 < μ) (hu : μ ≤ L) (n : ℕ) :
    ∑ i ∈ range n, ((ratio L μ)^i)⁻¹ ≤ 17*(L/μ) := by
  have hL := hμ.trans_le hu
  have hr : 0 < ratio L μ := by unfold ratio; positivity
  apply le_of_mul_le_mul_left _ hμ
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range n, ((16*L+μ)*((ratio L μ)^i)⁻¹ - (16*L+μ)*((ratio L μ)^(i+1))⁻¹) := by
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ,mul_inv]
      have he : (16*L+μ)*(ratio L μ)⁻¹ = 16*L := by
        rw [← div_eq_mul_inv,div_eq_iff hr.ne']; unfold ratio; field_simp
      linarith only [congrArg (fun z => z*((ratio L μ)^i)⁻¹) he]
    _ ≤ _ := by
      rw [sum_range_sub' (fun i => (16*L+μ)*((ratio L μ)^i)⁻¹),pow_zero,inv_one,mul_one]
      refine (sub_le_self _ (by positivity)).trans ?_
      field_simp; linarith only [hu]

/-- Amortized price of `n` strong rounds. -/
def strongCost (L μ Z n : ℝ) := 6*n+(5*n+288*Real.sqrt (L/μ)*Z)*logFactor Z (8*L/μ)

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
  {G : Game T S} {X : Set M} {Y : Set N} {p x : M} {q y : N} {μ R : ℝ}

theorem Region.strong_energy [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (hμ : 0 < μ)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (i : ℕ) : (
    let c := strong G.L μ
    let z := G.run c x y i
    8*(G.observed c x y i)^2 ≤ energy z p q ∧
      energy z p q ≤ ((ratio G.L μ)⁻¹)^i*(dist x p^2+dist y q^2)) := by
  have H := h.valid (strong_spec hμ h.modulus) h₀ i
  have hL := h.pos
  refine ⟨H.2.pilot,?_⟩
  rw [inv_pow,le_inv_mul_iff₀ (by unfold ratio; positivity)]
  simpa only [pow_zero,one_mul] using H.1

/-- A bound for the *sum* of the radii, independent of the number of rounds. -/
theorem radius_sum [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (hμ : 0 < μ)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (n : ℕ) :
    ∑ i ∈ range n, G.observed (strong G.L μ) x y i ≤ 24*Real.sqrt (G.L/μ)*R := by
  have hL := h.pos
  have hr := h.rad
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine (weighted_radii h (strong_spec hμ h.modulus) h₀ n).2.trans ?_
  rw [pow_zero,mul_one,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (inverse_sum hμ h.modulus n)
    (by positivity : 0 ≤ 32*(dist x p^2+dist y q^2))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ G.L/μ),
    show 0 ≤ (G.L/μ)*R^2 by positivity]

/-- **Corollary 6, strong case: amortized oracle bound.** Both pilots
are included even on rounds where the observed radius is zero. -/
theorem strong_cost [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (hμ : 0 < μ)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (n : ℕ) :
    ((G.run (strong G.L μ) x y n).cost : ℝ) ≤ strongCost G.L μ (zeta G.κ R) n := by
  have s := strong_spec hμ h.modulus
  have H := radius_charge h s h₀ n (s.one 0) (fun _ _ => le_rfl) (by positivity) (radius_sum h hμ h₀ n)
  refine H.trans_eq ?_
  unfold strongCost strong; ring

end Shrink
end Lemmata.RiemannianOptimism.Plain
