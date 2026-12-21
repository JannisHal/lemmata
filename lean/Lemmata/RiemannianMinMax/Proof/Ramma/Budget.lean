module

public import Lemmata.RiemannianMinMax.Proof.RammaEnvelopes

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

noncomputable section Schedules

/-- One common gap target for a reduced envelope and its final response. The
first modulus belongs to the envelope; swap the two roles in a primal call. -/
def target (μ ν K G ε : ℝ) : ℝ := (ε/G)^2 / ((2*K^2+1)*(2/μ) + 4/ν)

theorem target_spec {μ ν G ε : ℝ} (K : ℝ) (hμ : 0 < μ) (hν : 0 < ν) (hG : 0 < G) (hε : 0 < ε) : (
    let t := target μ ν K G ε
    0 < t ∧ G * Real.sqrt ((2*K^2+1)*(2*t/μ) + 4*t/ν) = ε) := by
  intro t
  have ht : 0 < (2*K^2+1)*(2/μ) + 4/ν := by positivity
  refine ⟨by unfold t target; positivity,?_⟩
  have he : (2*K^2+1)*(2*t/μ) + 4*t/ν = (ε/G)^2 := by
    rw [show (2*K^2+1)*(2*t/μ) + 4*t/ν = t * ((2*K^2+1)*(2/μ)+4/ν) by ring]
    exact div_mul_cancel₀ _ ht.ne'
  rw [he,Real.sqrt_sq (by positivity),mul_div_cancel₀ _ hG.ne']

def condition (γ μ ξ : ℝ) := riemaconSCCondition γ (riemaconSCModulus γ ξ μ)

def factor (γ μ ξ : ℝ) := riemaconSCGrowth ξ (condition γ μ ξ)

def tolerance (γ μ ξ ε : ℝ) := riemaconSCTolerance (condition γ μ ξ) (factor γ μ ξ) ε

/-- Count of mirror steps, excluding the initial proximal solve. -/
def rounds (γ μ ξ D ε : ℝ) := ⌈Real.logb 2 (2*D^2/(γ*ε)) / factor γ μ ξ⌉₊

theorem tolerance_pos {γ μ ξ ε : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hξ : 1 ≤ ξ) (hε : 0 < ε) :
    0 < tolerance γ μ ξ ε := by
  have hξ₀ := zero_lt_one.trans_le hξ
  have hc := (riemaconSCCondition_cap hγ hξ hμ).1
  unfold tolerance factor condition riemaconSCTolerance riemaconSCGrowth riemaconSCCondition
  positivity

/-- A common schedule for every feasible starting point and comparator. If the
distance is zero the log convention does not require any extra steps. -/
theorem rounds_spec {γ μ ξ D ε t : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hξ : 1 ≤ ξ) (hε : 0 < ε)
    (ht : 0 ≤ t) (hD : t ≤ D) {n : ℕ} (hn : rounds γ μ ξ D ε ≤ n) :
    Real.logb 2 (2*t^2/(γ*ε)) ≤ factor γ μ ξ * n := by
  have hf : 0 < factor γ μ ξ := by
    have hξ₀ := zero_lt_one.trans_le hξ
    have hc := (riemaconSCCondition_cap hγ hξ hμ).1
    unfold factor condition riemaconSCGrowth riemaconSCCondition
    positivity
  rcases ht.eq_or_lt with h|h
  · rw [← h,zero_pow two_ne_zero,mul_zero,zero_div,Real.logb_zero]; positivity
  apply le_trans (b := Real.logb 2 (2*D^2/(γ*ε)))
  · apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact div_le_div_of_nonneg_right (by gcongr) (by positivity)
  · rw [mul_comm (factor γ μ ξ),← div_le_iff₀ hf]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

/-- Uniform number of alternating rounds for a payoff with both diameters at
most `D`, sensitivity weight `w` and a common comparator bound `B`. -/
def alternating (D w B ε : ℝ) :=
  ⌈Real.logb 2 (max (w^2) (w^2)⁻¹ * (2*D^2) / (ε/(2*B))^2)⌉₊

theorem alternating_spec {D w B ε t u : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (ht : 0 ≤ t) (htD : t ≤ D) (hu : 0 ≤ u) (huD : u ≤ D) {n : ℕ} (hn : alternating D w B ε ≤ n) :
    2*B*Real.sqrt ((1/2:ℝ)^n * max (w^2) (w^2)⁻¹ * (t^2+u^2)) ≤ ε := by
  let E := (1/2:ℝ)^n * max (w^2) (w^2)⁻¹ * (t^2+u^2)
  have hb : E ≤ (1/2:ℝ)^n * (max (w^2) (w^2)⁻¹ * (2*D^2)) := by
    unfold E; rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [pow_le_pow_left₀ ht htD 2,pow_le_pow_left₀ hu huD 2]
  have he : E ≤ (ε/(2*B))^2 := rabr_distance_budget (by positivity) (by positivity) hb
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  change 2*B*Real.sqrt E ≤ ε
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,he⟩

/-- Unlike the accelerated levels, the weak proximal outer loop uses the initial
objective gap, not an upper bound on the distance to an unknown saddle. -/
def weakRounds (γ Δ ε : ℝ) := max 1 ⌈24 * Δ / (γ * ε^2)⌉₊

def weakTolerance (γ ρ ε : ℝ) := (γ*ε)^2 / (24*(γ+(γ⁻¹-ρ)⁻¹))

theorem weak_spec {γ ρ ε : ℝ} (Δ : ℝ) (hγ : 0 < γ) (hν : 0 < γ⁻¹ - ρ) (hε : 0 < ε) : (
    let σ := weakTolerance γ ρ ε
    let n := weakRounds γ Δ ε
    0 < n ∧ 0 < σ ∧ 24 * Δ ≤ γ * n * ε^2 ∧ 24 * σ * (γ + (γ⁻¹-ρ)⁻¹) = (γ*ε)^2) := by
  intro σ n
  refine ⟨Nat.succ_le_iff.mp (le_max_left ..),by unfold σ weakTolerance; positivity,?_,?_⟩
  · rw [show γ * (n:ℝ) * ε^2 = (n:ℝ) * (γ * ε^2) by ring,← div_le_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  · unfold σ weakTolerance
    rw [mul_comm 24,mul_assoc,div_mul_cancel₀ _ (by positivity)]

end Schedules
end Lemmata.RiemannianMinMax.Ramma
