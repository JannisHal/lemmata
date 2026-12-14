module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Hazard

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The witness cost for one pair on one branch. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable [Fintype V] {k : ℕ} {w : Draw (Role k) F}
  {L : Family V} {P θ : ℝ} {i : Fin k} {D : Bank V} {ρ : ℝ}

def err (W : Finset V) (B : Family V) (D : Bank V) (w : Draw (Role k) F) (i : Fin k)
    (u : Trial V) :=
  if label w (x i) ∈ D.active then
    test (endpoint w i ∈ D.get (label w (x i)) u.mask) +
      absence F W B (D.get (label w (x i))) (block (rest i) w) u
  else 0

def bad (W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k) F) (i : Fin k) (u : Trial V) :=
  test (special L i w) * err W B D w i u

def fee (N W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k) F) (i : Fin k) :=
  test (special L i w) * (64*danger N W B D i w)

lemma err_nn (W : Finset V) (B : Family V) (D : Bank V) (w : Draw (Role k) F) (i : Fin k)
    (u : Trial V) : 0 ≤ err W B D w i u := by
  unfold err
  split
  · exact add_nonneg (test_nn _) (test_nn _)
  · exact le_rfl

lemma bad_nn (W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k) F) (i : Fin k) (u : Trial V) : 0 ≤ bad W B D L w i u :=
  mul_nonneg (test_nn _) (err_nn _ _ _ _ _ _)

lemma fee_nn (N W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k) F) (i : Fin k) : 0 ≤ fee N W B D L w i :=
  mul_nonneg (test_nn _) (mul_nonneg (by norm_num) (danger_nn _ _ _ _ _ _))

lemma bad_bound (p : Panel F W s) (ha : 4*(4*k-3) ≤ s) (hw : Function.Injective (value w))
    (N : Finset V) (B : Family V) (D : Bank V) (L : Family V) (i : Fin k) :
    trial (ground N w i) F W (4*k-3) (bad W B D L w i) ≤ fee N W B D L w i := by
  have hf := ha.trans p.signal.ge
  have hg := ha.trans p.reserve.ge
  unfold bad fee
  rw [trial_scale]
  apply mul_le_mul_of_nonneg_left _ (test_nn _)
  refine (trial_inflate _ _ _ _ _ _ (err_nn W B D w i)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcard : (block (rest i) w).card = (rest i).card := card_image_of_injective _ hw
  by_cases hv : label w (x i) ∈ D.active
  · unfold err
    simp only [danger,ite_eq_left hv,loss,lifted,yes hcard,one_mul]
    rw [trial_add,trial_mask _ hf hg (fun R => test (endpoint w i ∈ D.get (label w (x i)) R))]
    exact le_rfl
  · simp [danger,err,hv,trial,layer_const hf,layer_const hg,ber_const]

def witnessFee (b K : ℕ) (P θ ρ : ℝ) :=
  64*(cost P θ b 2 2*((K:ℝ)/b+24*ρ))

lemma fee_avg [Nonempty ↥F] (p : Panel F W s) (ha : 4*(4*k-3) ≤ s)
    (ht : Valid D N (F ∪ W) s (4*k-3) K ρ B)
    (hr : 0 ≤ ρ) (hθ : 0 < θ) (hl : BranchingLists.bill L θ ≤ P) (hs : 3 ≤ F.card*θ)
    (i : Fin k) :
    avg (fun w : Draw (Role k) F => fee N W B D L w i) ≤ witnessFee F.card K P θ ρ := by
  simp only [fee,mul_left_comm (test _) 64,avg_scale]
  exact mul_le_mul_of_nonneg_left (hazard_prob p ha ht hr hθ hl hs i) (by norm_num)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
