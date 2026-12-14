module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Deny

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! After fixing a branch pair, all other positions are independent.
The enlarged requests transfer the error estimate to this panel. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable [Fintype V] {k : ℕ} {w : Draw (Role k) F}
  {L : Family V} {P θ : ℝ} {i : Fin k} {D : Bank V} {ρ : ℝ}

def absence (F W : Finset V) (B : Family V) (D : Rule V) (C : Finset V) (u : Trial V) :=
  test (Miss B (auxiliary F W u.extraF u.extraW (u.mask ∪ D u.mask)) C)

def miss (N F W : Finset V) (a : ℕ) (B : Family V) (D : Rule V) (C : Finset V) :=
  trial N F W a (absence F W B D C)

def loss (N W : Finset V) (B : Family V) (D : Rule V) (i : Fin k) (w : Draw (Role k) F) :=
  ber N (7/8) (fun R => test (endpoint w i ∈ D R)) +
    lifted (rest i) (miss N F W (4*k-3) B D) w

def danger (N W : Finset V) (B : Family V) (D : Bank V) (i : Fin k) (w : Draw (Role k) F) :=
  if label w (x i) ∈ D.active then loss N W B (D.get (label w (x i))) i w else 0

lemma miss_nn (N F W : Finset V) (a : ℕ) (B : Family V) (D : Rule V) (C : Finset V) :
    0 ≤ miss N F W a B D C := trial_nn fun _ => test_nn _

lemma loss_nn (N W : Finset V) (B : Family V) (D : Rule V) (i : Fin k) (w : Draw (Role k) F) :
    0 ≤ loss N W B D i w :=
  add_nonneg (ber_nonneg (by norm_num) (by norm_num) (fun _ _ => test_nn _))
    (mul_nonneg (test_nn _) (miss_nn _ _ _ _ _ _ _))

lemma danger_nn (N W : Finset V) (B : Family V) (D : Bank V) (i : Fin k) (w : Draw (Role k) F) :
    0 ≤ danger N W B D i w := by
  unfold danger
  split
  · exact loss_nn _ _ _ _ _ _
  · exact le_rfl

lemma loss_bound [Nonempty ↥F] (p : Panel F W s) (ha : 4*(4*k-3) ≤ s)
    (ht : Valid D N (F ∪ W) s (4*k-3) K ρ B) {v : V} (hv : v ∈ D.active)
    (i : Fin k) :
    avg (loss (F := F) N W B (D.get v) i) ≤ (K:ℝ)/F.card + 24*ρ := by
  unfold loss
  rw [avg_add]
  refine add_le_add ?_ ?_
  · rw [ber_swap_avg N (fun w R => test (endpoint w i ∈ D.get v R))]
    refine le_trans ?_ (ber_const N (7/8) ((K:ℝ)/F.card)).le
    apply ber_mono (by norm_num) (by norm_num)
    intro R _
    exact (hit_label F (ep i) _).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ht.get_card hv R)) (by positivity))
  · have hb : 4*k-3 ≤ F.card := by rw [p.signal]; omega
    refine (image_average _ _ (by rwa [card_rest]) _ (miss_nn _ _ _ _ _ _)).trans ?_
    rw [card_rest]
    have hi := i.isLt
    refine le_trans ?_ (ht.get_risk p (Subset.refl _) (by omega) ha hv)
    exact (trial_swap N F W (4*k-3) (absence F W B (D.get v))).le

lemma new_other_labels (N W : Finset V) (B : Family V) (D : Bank V) (i : Fin k)
    (w v : Draw (Role k) F) :
    danger N W B D i (splice (others i) w v) =
      if label w (x i) ∈ D.active then loss N W B (D.get (label w (x i))) i v else 0 := by
  have hx : label (splice (others i) w v) (x i) = label w (x i) := by
    simp [label,value,splice,others,pair]
  have he : endpoint (splice (others i) w v) i = endpoint v i := by
    simp [endpoint,value,splice]
  simp only [danger,hx,loss,lifted,he,block_in (rest_others i)]

lemma hazard_prob [Nonempty ↥F] (p : Panel F W s) (ha : 4*(4*k-3) ≤ s)
    (ht : Valid D N (F ∪ W) s (4*k-3) K ρ B)
    (hr : 0 ≤ ρ) (hθ : 0 < θ) (hl : BranchingLists.bill L θ ≤ P) (hs : 3 ≤ F.card*θ)
    (i : Fin k) :
    avg (fun w : Draw (Role k) F => test (special L i w) * danger N W B D i w) ≤
      cost P θ F.card 2 2 * ((K:ℝ)/F.card + 24*ρ) := by
  refine (average_product (others i) (fun w => test (special L i w)) (danger N W B D i)
    ((K:ℝ)/F.card + 24*ρ) (fun _ => test_nn _) ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (special_prob F hθ hl hs i) (by positivity))
  · intro w v
    have hd : Disjoint (pair i) (others i) := by simp [others,disjoint_left]
    simp only [special,Hit,block_out hd]
  · intro w
    simp only [new_other_labels]
    by_cases hv : label w (x i) ∈ D.active
    · simp only [ite_eq_left hv]
      exact loss_bound p ha ht hv i
    · simp only [ite_eq_right hv,avg_const]
      positivity

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
