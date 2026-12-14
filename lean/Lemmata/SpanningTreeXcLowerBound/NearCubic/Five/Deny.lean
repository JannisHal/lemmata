module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Greedy

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A branch must avoid all labels it owns in the support witnesses.
The extra sets cost a single charge per branch. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k r : ℕ} {w : Draw (Role k) F} {D : Fin r → Bank V}
  {L : Fin r → Family V} {i : Fin k} {z : V} {η δ : ℝ}

def denied (D : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (z : V) (u : Trial V) :=
  (z ∈ u.mask ∨ z ∈ u.pad) ∨
    ∃ j, special (L j) i w ∧ Used (D j) (label w (x i)) z u.mask

def denyFee (N : Finset V) (a s : ℕ) (D : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (z : V) :=
  7/8 + padFee a s + ∑ j, 64*ber N (7/8) (useCharge (D j) (L j) i z w)

lemma denyFee_nn (N : Finset V) (a s : ℕ) (D : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (z : V) : 0 ≤ denyFee N a s D L w i z :=
  add_nonneg (add_nonneg (by norm_num) (padFee_nn _ _)) (sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (ber_nonneg (by norm_num) (by norm_num)
      (fun _ _ => useCharge_nn _ _ _ _ _ _)))

lemma Panel.denied_bound (p : Panel F W s) (ha : 4*a ≤ s) (N : Finset V)
    (D : Fin r → Bank V) (L : Fin r → Family V) (w : Draw (Role k) F) (i : Fin k) (z : V) :
    trial (ground N w i) F W a (fun u => test (denied D L w i z u)) ≤
      denyFee N a s D L w i z := by
  let g := fun j (u : Trial V) => useCharge (D j) (L j) i z w u.mask
  have hn (u : Trial V) (_ : Fits (ground N w i) F W a u) :
      test (denied D L w i z u) ≤ test (z ∈ u.mask) + test (z ∈ u.pad) + ∑ j, g j u := by
    unfold denied
    refine (test_or _ _).trans (add_le_add (test_or _ _) ?_)
    have hnn (j) (_ : j ∈ univ) : 0 ≤ g j u := useCharge_nn _ _ _ _ _ _
    by_cases h : ∃ j, special (L j) i w ∧ Used (D j) (label w (x i)) z u.mask
    · obtain ⟨j,hj,hz⟩ := h
      refine (test_le _).trans (le_trans ?_ (single_le_sum hnn (mem_univ j)))
      simp [g,useCharge,yes hj,yes hz]
    · rw [no h]
      exact sum_nonneg hnn
  have hf := ha.trans p.signal.ge
  have hw := ha.trans p.reserve.ge
  refine (trial_mono hn).trans ?_
  rw [trial_add,trial_add,trial_sum _ _ _ _ _ g,trial_mask _ hf hw (fun R => test (z ∈ R))]
  refine add_le_add (add_le_add (ber_hit _ _) (p.pad_charge ha _ _)) (sum_le_sum ?_)
  intro j _
  rw [show g j = fun u => useCharge (D j) (L j) i z w u.mask from rfl,
    trial_mask _ hf hw (useCharge _ _ _ _ _)]
  exact mask_bound _ _ _ (useCharge_nn _ _ _ _ _)

variable [Nonempty ↥F]

lemma fee_bound (h : ∀ j, PairRates F k K (L j) η) (hη : 0 ≤ η)
    (hz : ∑ j, load N K (D j) z ≤ δ)
    (hδ : 7/8 + padFee a s + 64*η*δ ≤ 15/16) (i : Fin k) :
    avg (fun w : Draw (Role k) F => denyFee N a s D L w i z) ≤ 15/16 := by
  unfold denyFee
  rw [avg_add,avg_const,avg_sum _ (fun j w => 64*ber N (7/8) (useCharge (D j) (L j) i z w))]
  refine le_trans (add_le_add le_rfl ?_) hδ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [avg_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (use_mean (h j) N (D j) i z) (by norm_num)

lemma fee_product (h : ∀ j, PairRates F k K (L j) η) (hη : 0 ≤ η)
    (hz : ∑ j, load N K (D j) z ≤ δ)
    (hδ : 7/8 + padFee a s + 64*η*δ ≤ 15/16) (J : Finset (Fin k)) :
    avg (fun w : Draw (Role k) F => ∏ i ∈ J, denyFee N a s D L w i z) ≤ (15/16)^J.card := by
  induction J using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i J hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    simp_rw [mul_comm (denyFee N _ _ _ _ _ i z)]
    refine (average_product (pair i) (fun w => ∏ j ∈ J, denyFee N a s D L w j z)
      (fun w => denyFee N a s D L w i z) (15/16)
      (fun _ => prod_nonneg fun _ _ => denyFee_nn _ _ _ _ _ _ _ _) ?_ ?_).trans
        (mul_le_mul_of_nonneg_right ih (by norm_num))
    · intro w v
      apply prod_congr rfl
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      have he : label (splice (pair i) w v) (x j) = label w (x j) := by
        simp [label,value,splice,pair,mid,x,y,hji]
      simp only [denyFee,ber,useCharge,special,Hit,block_out (separate hji),he]
    · intro w
      have he (v : Draw (Role k) F) : denyFee N a s D L (splice (pair i) w v) i z =
          denyFee N a s D L v i z := by
        have hl : label (splice (pair i) w v) (x i) = label v (x i) := by
          simp [label,value,splice,pair]
        simp only [denyFee,ber,useCharge,special,Hit,block_in (Subset.refl _),hl]
      simp only [he]
      exact fee_bound h hη hz hδ i

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
