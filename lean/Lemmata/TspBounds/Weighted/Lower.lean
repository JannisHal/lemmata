module

public import Lemmata.TspBounds.Weighted.Result

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! All sufficiently large numbers of cities, including odd sizes.
The degree and the approximation factor are chosen independently of
the order of the instance and of the two formulation sizes. -/
noncomputable section
namespace TspWeighted
open Filter TspCount FixedHost.Rank

def chunk : ℕ := 108*blocks
def denom : ℕ := 2*chunk*(2*budget)
def fractionOfCities : ℝ := (denom:ℝ)⁻¹

lemma budget_pos : 0 < budget := by unfold budget; omega
lemma chunk_pos : 0 < chunk := by decide
lemma denom_pos : 0 < denom := by
  have := budget_pos
  have := chunk_pos
  unfold denom; positivity

lemma depth {n N d q : ℕ} (hN : chunk*n+q = N) (hq : q ≤ n)
    (hd : n ≤ 2*budget*d) : fractionOfCities*N ≤ d := by
  have he : N ≤ 2*chunk*n := by
    have hu := Nat.le_mul_of_pos_left n chunk_pos
    rw [mul_assoc]
    omega
  have hh : N ≤ denom*d := he.trans (by
    rw [denom,mul_assoc (2*chunk) (2*budget) d]
    exact Nat.mul_le_mul_left _ hd)
  rw [fractionOfCities,inv_mul_le_iff₀ (by exact_mod_cast denom_pos : 0 < (denom:ℝ))]
  exact_mod_cast hh

theorem sizes :
    ∀ᶠ N : ℕ in atTop, ∃ n d q : ℕ, 0 < n ∧ chunk*n+q = N ∧
      Scale n cutoff q ∧ Nonempty (Layout n d cutoff) ∧ fractionOfCities*N ≤ d := by
  let start := max (max cutoff chunk) (max budget (cutoff * allowance (6*blocks) cutoff))
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (layouts cutoff)
  filter_upwards [eventually_ge_atTop (max start n₀ * chunk)] with N hN
  let n := N / chunk
  let q := N % chunk
  let d := n / budget
  have hn : max start n₀ ≤ n := (Nat.le_div_iff_mul_le chunk_pos).mpr hN
  obtain ⟨hstart,hh⟩ := max_le_iff.mp hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp hstart
  obtain ⟨hc,hm⟩ := max_le_iff.mp ha
  obtain ⟨hd,hs⟩ := max_le_iff.mp hb
  have hq : q ≤ n := (Nat.mod_lt N chunk_pos).le.trans hm
  have he : chunk*n+q = N := Nat.div_add_mod _ _
  have ht : 1 ≤ d := Nat.div_pos hd budget_pos
  have hu : n ≤ 2*budget*d := by
    have hv : budget ≤ budget*d := Nat.le_mul_of_pos_right _ ht
    have hx : budget*d+n%budget = n := Nat.div_add_mod _ _
    have := Nat.mod_lt n budget_pos
    rw [mul_assoc]
    omega
  exact ⟨n,d,q,budget_pos.trans_le hd,he,⟨le_rfl,hc,by exact_mod_cast hs,hq⟩,
    h₀ n hh d (Nat.mul_div_le _ _),depth he hq hu⟩

/-- Exponential lower bounds at and below 1.022088 for the same
common affine model on integer metrics, for LP and real SDP. -/
theorem general :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, General N c := by
  have hp : 0 < fractionOfCities := inv_pos.mpr (by exact_mod_cast denom_pos)
  obtain ⟨c,u,δ,hc,hu,_,hg,N₁,h₁⟩ := Local.parameters (k := arity) strict hp
  obtain ⟨N₂,h₂⟩ := eventually_atTop.1 sizes
  refine ⟨c,hc,max N₁ N₂,?_⟩
  intro N hN
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp hN
  obtain ⟨n,d,q,hn,he,a,⟨A⟩,hd⟩ := h₂ N hN₂
  have : NeZero n := ⟨hn.ne'⟩
  exact from_layout A a he hu hg (h₁ N hN₁ d hd)

end TspWeighted
