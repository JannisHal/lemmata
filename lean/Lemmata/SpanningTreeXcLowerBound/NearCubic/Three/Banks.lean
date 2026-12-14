module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Placement

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Switch the support rules together with the numerical comparison.
The third choice changes only the precision for nearby triples. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t r : ℕ} {w : Draw (Role k t) F} {o : V → Fin k}
    {A J : Fin r → Family V} {D : Fin r × Bool → Bank V} {hi : Fin r → Bool}
    {L M : Fin r → Tier → Family V} {c P Q θ : Tier → ℝ}
    {X ξ δ η τ σ : ℝ} {ρ : Bool → ℝ} {p : Panel F W s}
    {U : Fin r → Draw (Role k t) F → Prop}

def bankAt (hi : Fin r → Bool) (j : Fin r) := tiers false (hi j) (hi j)
def riskAtTier (ρ : Bool → ℝ) (ξ : ℝ) :=
  tiers (ρ false) (ρ true + ξ*ρ false) (ρ true + ξ*ρ false)

lemma high_risk (hr : ∀ b, 0 ≤ ρ b) (hh : (∑ j, test (hi j = false)) ≤ (r:ℝ)*ξ) :
    (∑ j, ρ (hi j)) ≤ (r:ℝ)*(ρ true + ξ*ρ false) := by
  have hl j (_ : j ∈ univ) : ρ (hi j) ≤ ρ true + test (hi j = false)*ρ false := by
    cases hi j <;> simp [test,hr]
  refine (sum_le_sum hl).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← sum_mul]
  linarith [mul_le_mul_of_nonneg_right hh (hr false)]

lemma risk_bound (hr : ∀ b, 0 ≤ ρ b) (hh : (∑ j, test (hi j = false)) ≤ (r:ℝ)*ξ)
    (l : Tier) :
    (∑ j, ρ (bankAt hi j l)) ≤ (r:ℝ)*riskAtTier ρ ξ l := by
  cases l with
  | none => simp [bankAt,tiers,riskAtTier]
  | some b => cases b <;> exact high_risk hr hh

lemma sum_witness {P θ : ℝ} (hp : 0 ≤ P) (ht : 0 ≤ θ) (t a s K : ℕ)
    (hr : ∀ b, 0 ≤ ρ b) (hh : (∑ j, test (hi j = false)) ≤ (r:ℝ)*ξ) (l : Tier) :
    (∑ j, witnessFee t a s K P θ (ρ (bankAt hi j l))) ≤
      (r:ℝ)*witnessFee t a s K P θ (riskAtTier ρ ξ l) := by
  have hc := cost_nn hp ht s 2 2
  simp only [witnessFee,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hb := mul_le_mul_of_nonneg_left (risk_bound hr hh l)
    (show (0:ℝ) ≤ 8^(t+2)*cost P θ s 2 2*24 by positivity)
  linarith

structure Bounds (F : Finset V) [Nonempty ↥F] (k t K : ℕ)
    (U : Fin r → Draw (Role k t) F → Prop)
    (L M : Fin r → Tier → Family V) (J : Fin r → Family V)
    (c P Q θ : Tier → ℝ) (X η : ℝ) : Prop where
  tpos : ∀ l, 0 < θ l
  cpos : ∀ l, 0 ≤ c l
  ppos : ∀ l, 0 ≤ P l
  epos : 0 ≤ η
  size : ∀ l, 6 ≤ F.card * θ l
  entry : ∀ j l, BranchingLists.bill (L j l) (θ l) ≤ P l
  deep : ∀ j l, BranchingLists.bill (M j l) (θ l) ≤ Q l
  whole : ∀ j, avg (fun w => test (¬ U j w)) ≤ X
  owned : ∀ j l, L j l ⊆ J j
  rates : ∀ j, PairRates F 1 K (J j) η

def expense (k t r s K : ℕ) (c P Q θ : Tier → ℝ) (X ξ : ℝ) (ρ : Bool → ℝ) :=
  let a := arity k t
  (a:ℝ)*((a:ℝ)/s) + (r:ℝ)*X +
  (r:ℝ)*(∑ l, c l * tripleFee a s (P l) (Q l) (θ l)) +
  (k:ℝ)*((t:ℝ)*((r:ℝ)*(∑ l, c l * witnessFee t a s K (P l) (θ l) (riskAtTier ρ ξ l)))) +
  (2*s:ℝ)*(1-opening t)^k

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
