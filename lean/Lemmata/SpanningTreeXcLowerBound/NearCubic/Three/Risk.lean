module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Hazard

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A failure is charged for an exceptional ordered pair and its
own incident path. The side positions do not include the pair. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable [Fintype V] {k t : ℕ} {w : Draw (Role k t) F}
  {L : Family V} {P θ : ℝ} {i : Fin k} {h : Fin t} {D : Bank V} {ρ : ℝ}

def err (W : Finset V) (B : Family V) (D : Bank V) (w : Draw (Role k t) F)
    (i : Fin k) (h : Fin t) (u : Trial V) :=
  if low w i h ∈ D.active then
    touches (side i h) w (D.get (low w i h) u.mask) +
      absence F W B (D.get (low w i h)) (block (rest i h) w) u
  else 0

def bad (W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k t) F) (i : Fin k) (h : Fin t) (u : Trial V) :=
  test (special L i h w) * (touches (arm t i) w u.pad + err W B D w i h u)

def fee (N W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k t) F) (i : Fin k) (h : Fin t) :=
  test (special L i h w) * (8^(t+2)*((t+2)*padFee (arity k t) F.card + danger N W B D i h w))

lemma err_nn (W : Finset V) (B : Family V) (D : Bank V)
    (w : Draw (Role k t) F) (i : Fin k) (h : Fin t) (u : Trial V) : 0 ≤ err W B D w i h u := by
  unfold err
  split
  · exact add_nonneg (touches_nn _ _ _) (test_nn _)
  · exact le_rfl

lemma bad_nn (W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k t) F) (i : Fin k) (h : Fin t) (u : Trial V) :
    0 ≤ bad W B D L w i h u :=
  mul_nonneg (test_nn _) (add_nonneg (touches_nn _ _ _) (err_nn _ _ _ _ _ _ _))

lemma fee_nn (N W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k t) F) (i : Fin k) (h : Fin t) : 0 ≤ fee N W B D L w i h :=
  mul_nonneg (test_nn _) (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by positivity) (padFee_nn _ _)) (danger_nn _ _ _ _ _ _ _)))

lemma bad_bound (p : Panel F W s) (ha : 4*arity k t ≤ s) (hw : Function.Injective (value w))
    (N : Finset V) (B : Family V) (D : Bank V) (L : Family V) (i : Fin k) (h : Fin t) :
    trial (ground N w i) F W (arity k t) (bad W B D L w i h) ≤ fee N W B D L w i h := by
  have hf := ha.trans p.signal.ge
  have hg := ha.trans p.reserve.ge
  unfold bad fee
  rw [trial_scale]
  apply mul_le_mul_of_nonneg_left _ (test_nn _)
  refine (trial_upper N (block (arm t i) w) F W (arity k t)
    (fun u => add_nonneg (touches_nn _ _ u.pad) (err_nn _ _ _ _ _ _ u))).trans ?_
  rw [show (block (arm t i) w).card = t+2 from
    (card_image_of_injective _ hw).trans (card_arm _ _),trial_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · unfold touches
    rw [trial_sum _ _ _ _ _ (fun a (u : Trial V) => test (value w a ∈ u.pad))]
    refine (sum_le_sum (fun a _ => p.pad_charge ha N (value w a))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_arm,p.signal,Nat.cast_add,Nat.cast_ofNat]
  · have hcard : (block (rest i h) w).card = (rest i h).card := card_image_of_injective _ hw
    by_cases hv : low w i h ∈ D.active
    · unfold err
      simp only [danger,ite_eq_left hv,loss,lifted,yes hcard,one_mul]
      rw [trial_add,trial_mask _ hf hg (fun R => touches (side i h) w (D.get (low w i h) R))]
      exact le_rfl
    · unfold err
      simp [danger,hv,trial_const N hf hg]

omit [Fintype V] in
lemma special_prob (F : Finset V) [Nonempty ↥F] (hθ : 0 < θ)
    (hl : BranchingLists.bill L θ ≤ P) (hs : 3 ≤ F.card*θ) (i : Fin k) (h : Fin t) :
    avg (fun w : Draw (Role k t) F => test (special L i h w)) ≤ cost P θ F.card 2 2 :=
  hit_prob F hθ hl 2 _ (card_pair i h).le (by push_cast; linarith)

def witnessFee (t a s K : ℕ) (P θ ρ : ℝ) :=
  8^(t+2)*(cost P θ s 2 2*((t+2)*padFee a s + ((t+2)*((K:ℝ)/s)+24*ρ)))

lemma fee_avg [Nonempty ↥F] (p : Panel F W s) (ha : 4*arity k t ≤ s)
    (ht : Valid D N (F ∪ W) s (arity k t) K ρ B)
    (hr : 0 ≤ ρ) (hθ : 0 < θ) (hl : BranchingLists.bill L θ ≤ P) (hs : 3 ≤ F.card*θ)
    (i : Fin k) (h : Fin t) :
    avg (fun w : Draw (Role k t) F => fee N W B D L w i h) ≤
      witnessFee t (arity k t) F.card K P θ ρ := by
  simp only [fee,mul_left_comm (test _) ((8:ℝ)^(t+2)),avg_scale,witnessFee]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn := padFee_nn (arity k t) F.card
  refine (average_product (others i h) (fun w => test (special L i h w))
    (fun w => ((t:ℝ)+2)*padFee (arity k t) F.card + danger N W B D i h w)
    (((t:ℝ)+2)*padFee (arity k t) F.card + ((t+2)*((K:ℝ)/F.card)+24*ρ))
    (fun _ => test_nn _) ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (special_prob F hθ hl hs i h) (by positivity))
  · intro w v
    have hd : Disjoint (pair i h) (others i h) := by simp [others,disjoint_left]
    simp only [special,Hit,block_out hd]
  · intro w
    simp only [avg_add,avg_const,new_other_labels]
    refine add_le_add le_rfl ?_
    by_cases hv : low w i h ∈ D.active
    · simp only [ite_eq_left hv]
      exact loss_bound p ha ht hv i h
    · simp only [ite_eq_right hv,avg_const]
      positivity

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
