module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Banks

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Expected joint cost of selecting a single tree. All tiers and
all products use the same core, the same masks and the same owners. -/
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
variable [NeZero k]

def upfront (U : Fin r → Draw (Role k t) F → Prop) (L M : Fin r → Tier → Family V)
    (c : Tier → ℝ) (w : Draw (Role k t) F) :=
  test (¬ Function.Injective (value w)) + (∑ j, test (¬ U j w)) +
    blend c (fun j l => test (blocked (L j l) w) + test (bent (M j l) w))

lemma upfront_nn (hc : ∀ l, 0 ≤ c l) (U : Fin r → Draw (Role k t) F → Prop)
    (L M : Fin r → Tier → Family V) (w : Draw (Role k t) F) :
    0 ≤ upfront U L M c w :=
  add_nonneg (add_nonneg (test_nn _) (sum_nonneg fun _ _ => test_nn _))
    (blend_nn hc fun _ _ => add_nonneg (test_nn _) (test_nn _))

lemma upfront_bound [Nonempty ↥F] (h : Bounds F k t K U L M J c P Q θ X η) :
    avg (upfront U L M c) ≤ (arity k t:ℝ)*((arity k t:ℝ)/F.card) + (r:ℝ)*X +
      (r:ℝ)*(∑ l, c l * tripleFee (arity k t) F.card (P l) (Q l) (θ l)) := by
  unfold upfront
  rw [avg_add,avg_add,avg_sum _ (fun j w => test (¬U j w))]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · simpa only [card_role,arity] using collision F (Role k t)
  · refine (sum_le_sum fun j _ => h.whole j).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  · refine blend_bound h.cpos (fun j l (w : Draw (Role k t) F) =>
      test (blocked (L j l) w) + test (bent (M j l) w)) ?_
    intro j l
    rw [avg_add]
    exact add_le_add (edge_prob _ _ F (h.tpos l) (h.entry j l) (h.size l))
      (bent_prob _ _ F (h.tpos l) (h.deep j l) (h.size l))

variable [Fintype V]

def advance (N W : Finset V) (A : Fin r → Family V) (D : Fin r × Bool → Bank V)
    (hi : Fin r → Bool) (L : Fin r → Tier → Family V) (c : Tier → ℝ)
    (w : Draw (Role k t) F) (i : Fin k) :=
  ∑ a : Fin t, blend c (fun j l => fee N W (A j) (D (j,bankAt hi j l)) (L j l) w i a)

def totalFee (N W : Finset V) (A : Fin r → Family V) (D : Fin r × Bool → Bank V)
    (hi : Fin r → Bool) (L M : Fin r → Tier → Family V) (J : Fin r → Family V)
    (U : Fin r → Draw (Role k t) F → Prop) (c : Tier → ℝ) (w : Draw (Role k t) F) :=
  upfront U L M c w + (∑ i, advance N W A D hi L c w i) +
    ∑ z ∈ F ∪ W, ∏ i, denyFee N W (arity k t) D J w i z

omit [NeZero k] in
lemma advance_nn (hc : ∀ l, 0 ≤ c l) (N W : Finset V) (A : Fin r → Family V)
    (D : Fin r × Bool → Bank V) (hi : Fin r → Bool) (L : Fin r → Tier → Family V)
    (w : Draw (Role k t) F) (i : Fin k) :
    0 ≤ advance N W A D hi L c w i :=
  sum_nonneg fun _ _ => blend_nn hc fun _ _ => fee_nn _ _ _ _ _ _ _ _

variable [Nonempty ↥F]

omit [NeZero k] in
lemma advance_one (h : Bounds F k t K U L M J c P Q θ X η)
    (hr : Stock N p (arity k t) K ρ δ τ σ ξ A D hi) (ha : 4*arity k t ≤ s)
    (hp : ∀ b, 0 ≤ ρ b) (i : Fin k) (a : Fin t) :
    avg (fun w : Draw (Role k t) F =>
      blend c (fun j l => fee N W (A j) (D (j,bankAt hi j l)) (L j l) w i a)) ≤
      (r:ℝ)*(∑ l, c l * witnessFee t (arity k t) F.card K (P l) (θ l) (riskAtTier ρ ξ l)) := by
  rw [blend_avg c (fun j l (w : Draw (Role k t) F) =>
    fee N W (A j) (D (j,bankAt hi j l)) (L j l) w i a)]
  refine le_trans (blend_mono (g := fun j l =>
    witnessFee t (arity k t) F.card K (P l) (θ l) (ρ (bankAt hi j l))) h.cpos ?_) ?_
  · intro j l
    exact fee_avg p ha (hr.valid _) (hp _) (h.tpos l) (h.entry j l) (by linarith [h.size l]) i a
  rw [blend,sum_comm,mul_sum]
  apply sum_le_sum
  intro l _
  rw [← mul_sum,mul_left_comm (r:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_witness (h.ppos l) (h.tpos l).le _ _ _ _ hp hr.rare l)
    (h.cpos l)

omit [NeZero k] in
lemma advance_bound (h : Bounds F k t K U L M J c P Q θ X η)
    (hr : Stock N p (arity k t) K ρ δ τ σ ξ A D hi) (ha : 4*arity k t ≤ s)
    (hp : ∀ b, 0 ≤ ρ b) (i : Fin k) :
    avg (fun w : Draw (Role k t) F => advance N W A D hi L c w i) ≤
      (t:ℝ)*((r:ℝ)*(∑ l, c l * witnessFee t (arity k t) F.card K (P l) (θ l)
        (riskAtTier ρ ξ l))) := by
  unfold advance
  rw [avg_sum _ (fun a (w : Draw (Role k t) F) =>
    blend c (fun j l => fee N W (A j) (D (j,bankAt hi j l)) (L j l) w i a))]
  refine (sum_le_sum (fun a _ => advance_one h hr ha hp i a)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem expected_total (h : Bounds F k t K U L M J c P Q θ X η)
    (hr : Stock N p (arity k t) K ρ δ τ σ ξ A D hi) (ha : 4*arity k t ≤ s)
    (hp : ∀ b, 0 ≤ ρ b) (hδ : 1000000*η*δ + padFee (arity k t) s ≤ 1/256) :
    avg (totalFee N W A D hi L M J U c) ≤ expense k t r s K c P Q θ X ξ ρ := by
  unfold totalFee expense
  rw [avg_add,avg_add,avg_sum _ (fun i w => advance N W A D hi L c w i),
    avg_sum (F ∪ W) (fun z w => ∏ i, denyFee N W (arity k t) D J w i z)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · simpa only [p.signal] using upfront_bound h
  · refine (sum_le_sum (fun i _ => advance_bound h hr ha hp i)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,p.signal]
  · refine (sum_le_sum (fun z hz => owners p ha h.rates h.epos (hr.limit z hz) hδ univ t)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,card_union_of_disjoint p.separate,
      p.signal,p.reserve,Nat.cast_add,two_mul]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
