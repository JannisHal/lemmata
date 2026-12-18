module

public import Lemmata.BoundedIndependence.FixedHost.Local.TSP
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Local
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! Uniform asymptotic constants for every local family, after a fixed
gap and a fixed positive independence rate have been specified. -/

variable {a b c r : ℝ}

lemma absorb (hr : 0 ≤ r) (ha : 0 < a) (hc : 0 < c)
    (hx : 4*c/a ≤ b) (h : a*exp (4*b) ≤ c*(r+1)^2) :
    exp b ≤ r := by
  by_contra! hbad
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hx
  have hh : 4*c < a * exp (2*b) := by
    rw [div_le_iff₀ ha] at hx
    linarith [mul_lt_mul_of_pos_left
      (show b < exp (2*b) by linarith [Real.add_one_le_exp (2*b)]) ha]
  have hs : (r+1)^2 ≤ (2*exp b)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp b]
  have he : exp (4*b) = exp (2*b) * exp (2*b) := by
    rw [← Real.exp_add,show 2*b + 2*b = 4*b by ring]
  rw [he] at h
  have he' : (2*exp b)^2 = 4 * exp (2*b) := by
    rw [two_mul b,Real.exp_add]
    ring
  rw [he'] at hs
  linarith [mul_lt_mul_of_pos_right hh (Real.exp_pos (2*b)),mul_le_mul_of_nonneg_left hs hc.le]

theorem parameters {k : ℕ} {β γ κ : ℝ}
    (hgap : γ < β) (hκ : 0 < κ) :
    ∃ c u δ : ℝ, 0 < c ∧ 0 < u ∧ 0 < δ ∧ γ + k*u + δ ≤ β ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ d : ℕ, κ*N ≤ d →
        k ≤ d ∧ ∀ r : ℕ, δ*exp (speed u*d) ≤ 54*(r+1:ℝ)^2 → exp (c*N) ≤ r := by
  let δ := (β-γ)/2
  have hδ : 0 < δ := by unfold δ; linarith
  let u := δ/(k+1:ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hg : γ + k*u + δ ≤ β := by
    have hh : u * (k+1:ℝ) = δ := div_mul_cancel₀ _ (by positivity)
    unfold δ at *
    linarith
  let c := speed u*κ/4
  have hs := speed_pos hu
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max (k/κ) ((4*54/δ)/c))
  refine ⟨c,u,δ,hc,hu,hδ,hg,N₀,?_⟩
  intro N hN d hd
  have hn := lt_of_lt_of_le hN₀ (show (N₀:ℝ) ≤ N by exact_mod_cast hN)
  obtain ⟨hk,hx⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ hκ] at hk
  rw [div_lt_iff₀ hc] at hx
  have hkd : k ≤ d := by exact_mod_cast (show (k:ℝ) ≤ d by linarith)
  have hf : 4*54/δ ≤ c*N := by linarith
  have hh : δ*exp (4*(c*N)) ≤ δ*exp (speed u*d) := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    apply Real.exp_le_exp.mpr
    unfold c
    linarith [mul_le_mul_of_nonneg_left hd hs.le]
  exact ⟨hkd,fun _ h => absorb (by positivity) hδ (by norm_num) hf (hh.trans h)⟩

theorem local_exponential_on {k : ℕ} {β γ κ : ℝ}
    (hgap : γ < β) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (I X Y : Type) [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ),
      κ*N ≤ d → UniformTo φ (2*d) → UniformTo ψ (2*d) →
      ∀ (D : Cube I → Pricing (Fin N)) (α : ℝ), TourGap D φ ψ k α β γ →
      ∀ (Q : Pricing (Fin N) → Prop), (∀ x, Q (D (φ x))) →
      ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R],
      (LPOn Q E R α → exp (c*N) ≤ Fintype.card R) ∧
      (SDPOn Q E R α → exp (c*N) ≤ Fintype.card R) := by
  obtain ⟨c,u,δ,hc,hu,_,hg,N₀,h₀⟩ := parameters (k := k) hgap hκ
  refine ⟨c,hc,N₀,?_⟩
  intro N hN I X Y _ _ _ _ _ _ φ ψ d hd hφ hψ D α G Q hq E R _ _ _
  obtain ⟨hkd,hr⟩ := h₀ N hN d hd
  constructor
  · intro P
    refine hr _ ((G.lp_on hφ hψ le_rfl hu hkd hg hq P).trans ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)]
  · intro P
    exact hr _ (G.sdp_on hφ hψ le_rfl hu hkd hg hq P)

theorem local_exponential {k : ℕ} {β γ κ : ℝ}
    (hgap : γ < β) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (I X Y : Type) [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ),
      κ*N ≤ d → UniformTo φ (2*d) → UniformTo ψ (2*d) →
      ∀ (D : Cube I → Pricing (Fin N)) (α : ℝ), TourGap D φ ψ k α β γ →
      ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R],
      (TourLP N E R α → exp (c*N) ≤ Fintype.card R) ∧
      (PSD.TourSDP N E R α → exp (c*N) ≤ Fintype.card R) := by
  obtain ⟨c,hc,N₀,h₀⟩ := local_exponential_on (k := k) hgap hκ
  refine ⟨c,hc,N₀,?_⟩
  intro N hN I X Y _ _ _ _ _ _ φ ψ d hd hφ hψ D α G E R _ _ _
  have h := h₀ N hN I X Y φ ψ d hd hφ hψ D α G (fun _ => True) (fun _ => trivial) E R
  exact ⟨fun P => h.1 (restrictLP _ P),fun P => h.2 (restrictSDP _ P)⟩

end FixedHost.Rank.Local
