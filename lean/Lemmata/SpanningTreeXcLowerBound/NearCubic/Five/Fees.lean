module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Blend

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Cost of joint selection. The three comparisons may use different
budgets. They share the owner assignment and all support witnesses. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable [Fintype V] {k r : ℕ} [NeZero k] {w : Draw (Role k) F} {o : V → Fin k}
    {ι : Type} [Fintype ι] {A M J : Fin r → Family V} {D : Fin r → Bank V}
    {L : Fin r → ι → Family V} {c θ P : ι → ℝ} {ξ Q η ρ δ ν : ℝ}

structure Bounds (F : Finset V) [Nonempty ↥F] (k K : ℕ)
    (L : Fin r → ι → Family V) (J M : Fin r → Family V)
    (c P θ : ι → ℝ) (Q ξ η : ℝ) : Prop where
  tpos : ∀ t, 0 < θ t
  cpos : ∀ t, 0 ≤ c t
  epos : 0 ≤ η
  xpos : 0 < ξ
  xunit : ξ ≤ 1
  size : ∀ t, 3 ≤ F.card * θ t
  fit : 4*(k:ℝ) ≤ F.card*ξ
  entry : ∀ j t, BranchingLists.bill (L j t) (θ t) ≤ P t
  whole : ∀ j, BranchingLists.bill (M j) ξ ≤ Q
  owned : ∀ j t, L j t ⊆ J j
  rates : ∀ j, PairRates F k K (J j) η

def tripleFee (k s : ℕ) (P θ : ℝ) :=
  (3*k:ℝ)*((4*k:ℝ)*cost P θ s 3 3)

def expense (k r s K : ℕ) (c P θ : ι → ℝ) (Q ξ ρ : ℝ) :=
  (4*k:ℝ)*((4*k:ℝ)/s) + (r:ℝ)*fourPrice Q ξ s (4*k) +
  (r:ℝ)*(∑ t, c t * tripleFee k s (P t) (θ t)) +
  (k:ℝ)*(2*padFee (4*k-3) s + (r:ℝ)*(∑ t, c t * witnessFee s K (P t) (θ t) ρ)) +
  (2*s:ℝ)*(15/16)^k

def upfront (M : Fin r → Family V) (L : Fin r → ι → Family V) (c : ι → ℝ)
    (w : Draw (Role k) F) :=
  test (¬ Function.Injective (value w)) + (∑ j, test (crowd (M j) (core w))) +
    blend c (fun j t => test (blocked (L j t) w))

def advance (N W : Finset V) (s : ℕ) (A : Fin r → Family V) (D : Fin r → Bank V)
    (L : Fin r → ι → Family V) (c : ι → ℝ) (w : Draw (Role k) F) (i : Fin k) :=
  2*padFee (4*k-3) s + blend c (fun j t => fee N W (A j) (D j) (L j t) w i)

def totalFee (N W : Finset V) (s : ℕ) (A : Fin r → Family V) (D : Fin r → Bank V)
    (L : Fin r → ι → Family V) (J M : Fin r → Family V) (c : ι → ℝ) (w : Draw (Role k) F) :=
  upfront M L c w + (∑ i, advance N W s A D L c w i) +
    ∑ z ∈ F ∪ W, ∏ i, denyFee N (4*k-3) s D J w i z

omit [Fintype V] in
lemma upfront_nn (hc : ∀ t, 0 ≤ c t) (M : Fin r → Family V)
    (L : Fin r → ι → Family V) (w : Draw (Role k) F) :
    0 ≤ upfront M L c w :=
  add_nonneg (add_nonneg (test_nn _) (sum_nonneg fun _ _ => test_nn _))
    (blend_nn hc fun _ _ => test_nn _)

omit [NeZero k] in
lemma advance_nn (hc : ∀ t, 0 ≤ c t) (N W : Finset V) (s : ℕ) (A : Fin r → Family V)
    (D : Fin r → Bank V) (L : Fin r → ι → Family V) (w : Draw (Role k) F) (i : Fin k) :
    0 ≤ advance N W s A D L c w i :=
  add_nonneg (mul_nonneg (by norm_num) (padFee_nn _ _))
    (blend_nn hc fun _ _ => fee_nn _ _ _ _ _ _ _)

variable [Nonempty ↥F] {p : Panel F W s}

omit [Fintype V] in
lemma upfront_bound (h : Bounds F k K L J M c P θ Q ξ η) :
    avg (upfront (F := F) (k := k) M L c) ≤
      (4*k:ℝ)*((4*k:ℝ)/F.card) + r*fourPrice Q ξ F.card (4*k) +
      (r:ℝ)*(∑ t, c t * tripleFee k F.card (P t) (θ t)) := by
  unfold upfront
  rw [avg_add,avg_add,avg_sum _ (fun j w => test (crowd (M j) (core w)))]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · simpa only [card_role,Nat.cast_mul,Nat.cast_ofNat] using collision F (Role k)
  · have hb j := crowd_prob F h.xpos h.xunit (h.whole j) (univ : Finset (Role k))
      (by simpa only [card_univ,card_role,Nat.cast_mul,Nat.cast_ofNat] using h.fit)
    refine (sum_le_sum fun j _ => hb j).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,card_univ,card_role]
  · exact blend_bound h.cpos (fun j t (w : Draw (Role k) F) => test (blocked (L j t) w))
      fun j t => positions3_prob k F (h.tpos t) (h.entry j t) (h.size t)

omit [NeZero k] in
lemma advance_bound (h : Bounds F k K L J M c P θ Q ξ η)
    (hr : Ready N p (4*k-3) K δ ρ ν A D) (ha : 4*(4*k-3) ≤ s) (hp : 0 ≤ ρ) (i : Fin k) :
    avg (fun w : Draw (Role k) F => advance N W s A D L c w i) ≤
      2*padFee (4*k-3) s + (r:ℝ)*(∑ t, c t * witnessFee F.card K (P t) (θ t) ρ) := by
  unfold advance
  rw [avg_add,avg_const]
  exact add_le_add le_rfl (blend_bound h.cpos
      (fun j t (w : Draw (Role k) F) => fee N W (A j) (D j) (L j t) w i)
      fun j t => fee_avg p ha (hr.valid j) hp (h.tpos t) (h.entry j t) (h.size t) i)

theorem expected_total (h : Bounds F k K L J M c P θ Q ξ η)
    (hr : Ready N p (4*k-3) K δ ρ ν A D) (ha : 4*(4*k-3) ≤ s) (hp : 0 ≤ ρ)
    (hδ : 7/8 + padFee (4*k-3) s + 64*η*δ ≤ 15/16) :
    avg (totalFee (F := F) (k := k) N W s A D L J M c) ≤ expense k r s K c P θ Q ξ ρ := by
  unfold totalFee expense
  rw [avg_add,avg_add,avg_sum _ (fun i w => advance N W s A D L c w i),
    avg_sum (F ∪ W) (fun z w => ∏ i, denyFee N (4*k-3) s D J w i z)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · simpa only [p.signal] using upfront_bound h
  · refine (sum_le_sum (fun i _ => advance_bound h hr ha hp i)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,p.signal]
  · refine (sum_le_sum (fun z hz => fee_product h.rates h.epos (hr.limit z hz) hδ univ)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,card_union_of_disjoint p.separate,
      p.signal,p.reserve,Nat.cast_add,two_mul]

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
