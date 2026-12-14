module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.XC

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A signed version with an explicit additive remainder. It covers both
the degree estimate at a prescribed label and very small increments
of a monotone family. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {q : ℕ} {f g : Finset V → ℝ}

lemma envelope (G : Finset V) (hq : 0 < q)
    (h : ∀ X, |g X| ≤ f X) (hf : ∀ X, f X ≤ 1) :
    squareMass G q g ≤ 4*(mean G f + (1/4)^q)^2 := by
  let s := squareMass G q g
  have hs0 : 0 ≤ s := by
    unfold s
    rw [← smoothed_energy G hq]
    exact energy_nn _ _ _
  rcases eq_or_lt_of_le hs0 with he | hs
  · change s ≤ _
    rw [← he]
    positivity
  let R := 2*Real.sqrt s
  have hR : 0 < R := by unfold R; positivity
  let P := poly G (smoothed G q g)
  have hpoly : ber G (1/2) (fun W => ((P W)^2)^q) ≤ s^q := by
    simpa only [P,s,smoothed_energy G hq] using moment G hq (smoothed G q g)
  have hp (X) : g X * P X ≤ R * f X + (R/(R^2)^q)*((P X)^2)^q := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (h X) (abs_nonneg _)).trans ?_
    simpa only [sq_abs] using tail (x := |P X|) hR hq
      ((abs_nonneg _).trans (h X)) (hf X)
  have hpoint := ber_mono (G := G) (p := 1/2) (by norm_num) (by norm_num)
    (fun W _ => hp W)
  rw [ber_lin, smoothed_pairing] at hpoint
  have haux : (R/(R^2)^q)*s^q = R*(1/4:ℝ)^q := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    have hsR : R^2 = 4*s := by unfold R; rw [mul_pow, Real.sq_sqrt hs.le]; ring
    rw [hsR, show s/(4*s) = 1/4 by field_simp]
  have hup : s ≤ R * mean G f + R * (1/4:ℝ)^q := by
    rw [← haux]
    exact hpoint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpoly (by positivity)))
  have hsqrt : Real.sqrt s ≤ 2*(mean G f + (1/4)^q) := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hs)
    rw [← sq, Real.sq_sqrt hs.le]
    unfold R at hup
    linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg s) hsqrt 2
  rw [Real.sq_sqrt hs.le, mul_pow] at hsq
  exact hsq.trans (by norm_num)

lemma signed_bound (G : Finset V) (hq : 0 < q)
    (h : ∀ X, |g X| ≤ f X) (hf : ∀ X, f X ≤ 1)
    (hl : (1/4:ℝ)^q ≤ mean G f) :
    squareMass G q g ≤ 16*(mean G f)^2 := by
  have hm : 0 ≤ mean G f := mean_nn G fun X => (abs_nonneg _).trans (h X)
  refine (envelope G hq h hf).trans ?_
  calc
    _ ≤ 4 * (2*mean G f)^2 := by gcongr; linarith
    _ = _ := by ring

lemma weight_eq (q : ℕ) : base q = rho q := by simp [base,theta]

lemma scalar_eq (q : ℕ) : base q = 1/(8*(q:ℝ)) := weight_eq q

lemma energy_sum (G : Finset V) (hq : 0 < q)
    (h : ∀ X, |g X| ≤ f X) (hf : ∀ X, f X ≤ 1) :
    ∑ J ∈ G.powerset, (base q)^J.card * |fourier G g J|^2
      ≤ 4*(mean G f + (1/4)^q)^2 := by
  simp only [weight_eq, sq_abs]
  exact envelope G hq h hf

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
