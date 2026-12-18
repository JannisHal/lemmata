module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Seed

/-! The proximity theorem required by the LP amplifier, with an absolute query
bound and linear rejection. No assumption on PCPs or explicit expanders. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter
namespace LPPCP

/-- One verifier per parity system, simultaneously for *all* distances.
Each tape makes one word query and six proof queries. -/
theorem parity_testers : ∃ (t : ℕ) (C : ℝ), 0 < C ∧
    ∀ {M : ℕ}, 0 < M → ∀ H : Finset (Mask M), H.card ≤ M →
    ∃ (p R : ℕ) (T : Fin R → LocalTest M p 7), 0 < R ∧ p+R ≤ (M+1)^t ∧
      (∀ z, passes H z → ∃ π, ∀ i, (T i).reject z π = false) ∧
      ∀ z π, ∃ y, passes H y ∧ dist z y / M ≤ C * localRejection T z π := by
  obtain ⟨d,C,hC,h⟩ := Near.presentation_pcpp
  refine ⟨5*d,C,hC,?_⟩
  intro M hm H hH
  have hz : passes H (zeroWord M) := by
    intro S _; apply bit_inj; rw [bit_parity]; simp [zeroWord,chi,bit]
  obtain ⟨p,R,T,hR,hs,he,hd⟩ := h hm _ _ ⟨_,hz⟩ (Near.Seed.describes H hH)
  exact ⟨p,R,T,hR,hs.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (Near.Seed.size H hm hH) d),
    he,hd⟩

/-- Discharge the precise interface in `LPPCP.PCPP`. -/
theorem parity_pcpp : ParityPCPP := by
  obtain ⟨t,C,hC,h⟩ := parity_testers
  intro ε hε
  refine ⟨ε/C,7,t,by positivity,by decide,?_⟩
  intro M hm H hH
  obtain ⟨p,R,T,hR,hs,he,hd⟩ := h hm H hH
  refine ⟨p,R,T,hR,hs,he,?_⟩
  intro z π hz
  obtain ⟨y,hy,hy'⟩ := hd z π
  rw [div_le_iff₀ hC,mul_comm]
  exact (hz y hy).le.trans hy'

theorem linear_pcpp : LinearPCPP := parity_pcpp.linear

/-- The gap reduction for arbitrary binary linear evaluation maps is unconditional. -/
theorem amplify_linear {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (K d t : ℕ) (c h : ℝ),
      0 < mix 1 d * c / (K+1:ℝ) ∧ mix 1 d * c / (K+1:ℝ) < mix 1 d * h / (K+1:ℝ) ∧
      mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ {X : Type} {n m : ℕ} {δ : ℝ},
      ∀ (u : X → Cube m) (A : System n m), 0 < m → 1 ≤ δ*m → δ ≤ 1 →
      (∀ x y, δ ≤ dist (u x) (eval A y) / m) →
      Nonempty (Reduction u (eval A) (ρ*δ) (sampleSize m γ) K d t c h) :=
  linear_amplification linear_pcpp hρ hr

/-- Corollary 9 with the verifier, seed family, analytic bound, sparse sampler
and polynomial rank loss all proved. -/
theorem amplified_unconditional {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c h κ : ℝ), 1 ≤ L ∧ 0 < κ ∧
      0 < mix 1 d * c / (K+1:ℝ) ∧ mix 1 d * c / (K+1:ℝ) < mix 1 d * h / (K+1:ℝ) ∧
      mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      Nonempty (Amplified (3*n) (n*L) L (sampleSize (n*L) γ) K d t ρ c h
        (Real.exp (κ*((n*L:ℕ):ℝ)^(1/14:ℝ)))) :=
  amplified_of_parity_pcpp parity_pcpp hρ hr
end LPPCP
