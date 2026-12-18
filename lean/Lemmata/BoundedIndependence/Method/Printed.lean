module

public import Lemmata.BoundedIndependence.FixedHost.Local.Additive
public import Lemmata.BoundedIndependence.FixedHost.Rank.SmallGap
public import Lemmata.BoundedIndependence.FixedHost.PSD.Rank
public import Lemmata.BoundedIndependence.FixedHost.PSD.Approx
public import Lemmata.ExtendedFormulations.Main
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The analytic results of Section 2 of the main paper in their printed form: absolute
constants `c` and `C`, a noise parameter `0 < s < 1`, and the nonnegative and positive
semidefinite ranks of the extended-formulation core. The formal estimates of `FixedHost` are
stated with the rate `speed u` for `s = e^{-u}`; here it is bounded below by `κ0 (1-s)^{3/2}`. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped BigOperators
open Real (exp log)
namespace Method

/-- The absolute constant in the exponent of the printed estimates. -/
def κ0 : ℝ := (1/32 : ℝ)^(3/2:ℝ) / (4*(2*Improve.big+1))

lemma κ0_pos : 0 < κ0 := by
  have := Improve.big_pos
  unfold κ0; positivity

/-- For `s = e^{-u}` the rate of the formal estimates is at least `κ0 (1-s)^{3/2}`. -/
lemma speed_ge {u : ℝ} (hu : 0 < u) : κ0 * (1 - rho u)^(3/2:ℝ) ≤ speed u := by
  set a := rho (u/16) with ha
  have ha0 : 0 < a := rho_pos _
  have ha1 : a ≤ 1 := rho_le (by linarith)
  have hpow : rho u = a^16 := by
    rw [ha, rho, rho, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ a - 1 by linarith) 16
  have h1 : 1 - rho u ≤ 16 * (1 - a) := by
    rw [hpow]; push_cast at hb; nlinarith
  have h2 : 0 ≤ 1 - rho u := by linarith [rho_le hu.le]
  have h3 : (1 - rho u)/32 ≤ (1 - a)/(1 + a) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hD : 0 < 4*(2*Improve.big+1) := by have := Improve.big_pos; positivity
  have key : ((1 - rho u)/32)^(3/2:ℝ) ≤ ((1 - a)/(1 + a))^(3/2:ℝ) :=
    Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have hm : (1/32:ℝ)^(3/2:ℝ) * (1 - rho u)^(3/2:ℝ) = ((1 - rho u)/32)^(3/2:ℝ) := by
    rw [← Real.mul_rpow (by norm_num) h2]; congr 1; ring
  calc κ0 * (1 - rho u)^(3/2:ℝ)
      = ((1/32:ℝ)^(3/2:ℝ) * (1 - rho u)^(3/2:ℝ)) / (4*(2*Improve.big+1)) := by
        unfold κ0; ring
    _ = ((1 - rho u)/32)^(3/2:ℝ) / (4*(2*Improve.big+1)) := by rw [hm]
    _ ≤ ((1 - a)/(1 + a))^(3/2:ℝ) / (4*(2*Improve.big+1)) :=
        div_le_div_of_nonneg_right key hD.le
    _ = speed u := by simp only [speed, gain, ha]

/-- `s = e^{-u}` for `u = -log s`. -/
lemma rho_neg_log {s : ℝ} (hs : 0 < s) : rho (-log s) = s := by
  simp [rho, Real.exp_log hs]

lemma neg_log_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) : 0 < -log s := by
  have := Real.log_neg hs hs'; linarith

/-- The exponent comparison used repeatedly: a smaller rate gives a smaller left side. -/
lemma exp_compare {δ a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (h : 0 ≤ δ → δ * exp (b * d) ≤ B) : δ * exp (a * d) ≤ B := by
  rcases le_or_gt 0 δ with hδ | hδ
  · refine le_trans ?_ (h hδ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hd)) hδ
  · have : δ * exp (a * d) < 0 := mul_neg_of_neg_of_pos hδ (Real.exp_pos _)
    linarith

section Factors
variable {X Y : Type} {M : X → Y → ℝ}

/-- A nonnegative factorization of the core library as factors of `FixedHost`. -/
lemma nnFactors_of_rank {r : ℕ} (h : nonnegRank (M : Matrix X Y ℝ) ≤ r) :
    Nonempty (NNFactors M (Fin r)) := by
  obtain ⟨T, U, hT, hU, hTU⟩ := nonnegRank_le_iff.mp h
  exact ⟨⟨fun i x => T x i, fun i y => U i y, fun i x => hT x i, fun i y => hU i y,
    fun x y => hTU x y⟩⟩

/-- A positive semidefinite factorization of the core library as factors of `FixedHost`. -/
lemma psdFactors_of_rank {r : ℕ} (h : psdRank (M : Matrix X Y ℝ) ≤ r) :
    Nonempty (PSD.Factors M (Fin r)) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := psdRank_le_iff.mp h
  exact ⟨⟨A, B, hA, hB, fun x y => (hAB x y).trans (PSD.pair_trace _ (hB y).isHermitian).symm⟩⟩
end Factors

/-- **Theorem 2.1 (rank lower bound), printed form.** Uniform indices; the column polynomials
need values at most one at the row words, and a factorization supplies nonnegativity. -/
theorem rank_lower_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I X Y : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y] [Nonempty X]
        [Nonempty Y] (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ),
        UniformTo φ (2*d) → UniformTo ψ (2*d) →
        ∀ (M : X → Y → ℝ) (F : Y → Rank.Field I), (∀ y, Local.Degree d (F y)) →
        (∀ x y, M x y = F y (φ x)) → (∀ x y, M x y ≤ 1) →
        ∀ s δ : ℝ, 0 < s → s < 1 → (𝔼 y, noise (s^2) (F y) (ψ y)) ≤ -δ →
          (∀ r : ℕ, nonnegRank (M : Matrix X Y ℝ) ≤ r →
            δ * exp (c * d * (1 - s)^(3/2:ℝ)) ≤ C * r) ∧
          (∀ r : ℕ, psdRank (M : Matrix X Y ℝ) ≤ r →
            δ * exp (c * d * (1 - s)^(3/2:ℝ)) ≤ C * r^2) := by
  refine ⟨κ0, 54, κ0_pos, by norm_num, ?_⟩
  intro I X Y _ _ _ _ _ _ φ ψ d hφ hψ M F hF he h1 s δ hs0 hs1 hn
  set u := -log s with hu_def
  have hu : 0 < u := neg_log_pos hs0 hs1
  have hrho : rho u = s := rho_neg_log hs0
  have W : Local.Witness φ ψ M d u δ := ⟨h1, F, hF, he, by rw [hrho]; exact hn⟩
  have hrate : κ0 * (1 - s)^(3/2:ℝ) ≤ speed u := by rw [← hrho]; exact speed_ge hu
  have hab : κ0 * d * (1 - s)^(3/2:ℝ) = (κ0 * (1 - s)^(3/2:ℝ)) * d := by ring
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨G⟩ := nnFactors_of_rank hr
    have h := W.nonnegative hφ hψ le_rfl hu G
    rw [Fintype.card_fin] at h
    rw [hab]
    exact exp_compare hrate (Nat.cast_nonneg d) (by positivity) fun _ => by linarith
  · obtain ⟨G⟩ := psdFactors_of_rank hr
    have h := W.semidefinite hφ hψ le_rfl hu G
    rw [Fintype.card_fin] at h
    rw [hab]
    exact exp_compare hrate (Nat.cast_nonneg d) (by positivity) fun _ => h

/-- **Corollary 2.2 (shifted distance), printed form.** -/
theorem shifted_distance :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I X Y : Type} [DecidableEq I] [Fintype I] [Nonempty I] [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ), 1 ≤ d →
        UniformTo φ (2*d) → UniformTo ψ (2*d) → ∀ η : ℝ, 0 < η → η ≤ 1 →
          (∀ r : ℕ, nonnegRank (fun x y => gap η (φ x) (ψ y) : Matrix X Y ℝ) ≤ r →
            η * exp (c * d * η^(3/2:ℝ)) ≤ C * r) ∧
          (∀ r : ℕ, psdRank (fun x y => gap η (φ x) (ψ y) : Matrix X Y ℝ) ≤ r →
            η * exp (c * d * η^(3/2:ℝ)) ≤ C * r^2) := by
  refine ⟨rate, 108, rate_pos, by norm_num, ?_⟩
  intro I X Y _ _ _ _ _ _ _ φ ψ d hd hφ hψ η hη hη'
  have hab : rate * d * η^(3/2:ℝ) = (rate * η^(3/2:ℝ)) * d := by ring
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨G⟩ := nnFactors_of_rank hr
    have h := separated hφ hψ le_rfl hd hη hη' G
    rw [Fintype.card_fin] at h
    rw [hab]
    exact exp_compare (power_gain hη hη') (Nat.cast_nonneg d) (by positivity)
      fun _ => by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  · obtain ⟨G⟩ := psdFactors_of_rank hr
    have h := PSD.shift_power hφ hψ le_rfl hd hη hη' G
    rw [Fintype.card_fin] at h
    rw [hab]
    exact le_of_eq_of_le (by ring) h

/-- **Theorem 2.3 (approximation by positive semidefinite polynomials), printed form.** The
function `g` bounds the largest eigenvalue of `Q` pointwise, so that `len g` plays the role of
`‖Q‖_{2,op}`; the error is the mean-square Frobenius norm. -/
theorem positive_approximation :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I R : Type} [DecidableEq I] [Fintype I] [Fintype R] [DecidableEq R]
        (Q : Cube I → PSD.Mat R), (∀ z, (Q z).PosSemidef) →
        ∀ g : Rank.Field I, (∀ z, 0 ≤ g z) → (∀ z v, PSD.quad (Q z) v ≤ PSD.norm2 v * g z) →
        ∀ s : ℝ, 0 < s → s < 1 → ∀ d : ℕ,
        ∃ P : Cube I → PSD.Mat R, (∀ z, (P z).PosSemidef) ∧
          (∀ i j, PSD.Degree d (fun z => P z i j)) ∧
          Real.sqrt (𝔼 z, ∑ i, ∑ j, (noise s (fun z => Q z i j) z - P z i j)^2) ≤
            C * Fintype.card R * exp (-(c * d * (1 - s)^(3/2:ℝ))) * len g := by
  refine ⟨κ0, 27, κ0_pos, by norm_num, ?_⟩
  intro I R _ _ _ _ Q hQ g hg hdom s hs0 hs1 d
  set u := -log s with hu_def
  have hu : 0 < u := neg_log_pos hs0 hs1
  have hrho : rho u = s := rho_neg_log hs0
  set B := 27 * exp (-(speed u*d)) * len g with hB
  obtain ⟨P, hP, hdeg, herr⟩ :=
    PSD.positive_approx (M := Q) hu d hQ hg (fun v x => hdom x v)
  refine ⟨P, hP, hdeg, ?_⟩
  have hB0 : 0 ≤ B := by rw [hB]; have := len_nn g; positivity
  have hsq : ∀ i j, (𝔼 z, (noise s (fun z => Q z i j) z - P z i j)^2) ≤ B^2 := by
    intro i j
    have h := herr i j
    have h2 : len (fun x => heat u (PSD.entry Q i j) x - P x i j) ^ 2 ≤ B^2 :=
      pow_le_pow_left₀ (len_nn _) h 2
    rw [len_sq] at h2
    simp only [square, heat, hrho] at h2
    exact h2
  have hsum : (𝔼 z, ∑ i, ∑ j, (noise s (fun z => Q z i j) z - P z i j)^2) ≤
      (Fintype.card R * B)^2 := by
    rw [Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm]
    calc (∑ i, ∑ j, 𝔼 z, (noise s (fun z => Q z i j) z - P z i j)^2)
        ≤ ∑ _i : R, ∑ _j : R, B^2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq i j
      _ = (Fintype.card R * B)^2 := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hroot : Real.sqrt (𝔼 z, ∑ i, ∑ j, (noise s (fun z => Q z i j) z - P z i j)^2) ≤
      Fintype.card R * B := by
    rw [show Fintype.card R * B = Real.sqrt ((Fintype.card R * B)^2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hsum
  refine hroot.trans ?_
  have hrate : κ0 * (1 - s)^(3/2:ℝ) ≤ speed u := by rw [← hrho]; exact speed_ge hu
  have he : exp (-(speed u * d)) ≤ exp (-(κ0 * d * (1 - s)^(3/2:ℝ))) := by
    apply Real.exp_le_exp.mpr
    have : κ0 * (1 - s)^(3/2:ℝ) * d ≤ speed u * d :=
      mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg d)
    linarith
  rw [hB]
  have hl := len_nn g
  have hc : (0:ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  calc (Fintype.card R:ℝ) * (27 * exp (-(speed u * d)) * len g)
      = 27 * Fintype.card R * exp (-(speed u * d)) * len g := by ring
    _ ≤ 27 * Fintype.card R * exp (-(κ0 * d * (1 - s)^(3/2:ℝ))) * len g := by gcongr

end Method
