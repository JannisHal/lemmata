module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Witness

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Separate placement counts. An arbitrary third position only occurs
in the test of the list with bounded precision. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} {w : Draw (Role k t) F}
  {L M : Family V} {p q : Pos k t} {P θ : ℝ}

lemma card_pos_le (k t : ℕ) : Fintype.card (Pos k t) ≤ arity k t := by
  rw [card_interior,arity]
  exact Nat.mul_le_mul_right _ (by omega)

lemma cost_nn (h : 0 ≤ P) (hθ : 0 ≤ θ) (s d b : ℕ) : 0 ≤ cost P θ s d b := by
  unfold cost
  positivity

omit [DecidableEq V] in
lemma bill_nn (hl : BranchingLists.bill L θ ≤ P) (hθ : 0 ≤ θ) : 0 ≤ P :=
  le_trans (sum_nonneg fun _ _ => pow_nonneg hθ _) hl

lemma edge_prob (k t : ℕ) [NeZero k] (F : Finset V) [Nonempty ↥F]
    (hθ : 0 < θ) (hl : BranchingLists.bill L θ ≤ P) (hs : 6 ≤ F.card*θ) :
    avg (fun w : Draw (Role k t) F => test (blocked L w)) ≤
      (arity k t:ℝ)*((arity k t:ℝ)*cost P θ F.card 3 3) := by
  let f := fun q (w : Draw (Role k t) F) => test (∃ z, Hit L 3 (positions3 q z) w)
  have hu (q : Pos k t) : avg (f q) ≤ (arity k t:ℝ)*cost P θ F.card 3 3 := by
    refine (avg_union (S := univ) (U := fun z w => test (Hit L 3 (positions3 q z) w))
      (fun _ _ _ => test_nn _) (fun w ⟨z,hz⟩ => ⟨z,mem_univ _,(yes hz).ge⟩)).trans ?_
    refine (sum_le_sum (fun z _ => hit_prob F hθ hl 3 _ (positions3_small q z)
      (by push_cast; linarith))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,card_role,arity]
  refine (avg_union (S := (univ : Finset (Pos k t))) (U := f)
    (fun _ _ _ => test_nn _) (fun w ⟨q,_,hq⟩ => ⟨q,mem_univ _,(yes hq).ge⟩)).trans ?_
  refine (sum_le_sum (fun q _ => hu q)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_pos_le k t))
    (mul_nonneg (Nat.cast_nonneg _) (cost_nn (bill_nn hl hθ.le) hθ.le _ _ _))

lemma bent_prob (k t : ℕ) [NeZero k] (F : Finset V) [Nonempty ↥F]
    (hθ : 0 < θ) (hl : BranchingLists.bill M θ ≤ P) (hs : 6 ≤ F.card*θ) :
    avg (fun w : Draw (Role k t) F => test (bent M w)) ≤
      (arity k t:ℝ)*cost P θ F.card 6 3 := by
  refine (avg_union (S := univ) (U := fun q w => test (Hit M 3 (nearby q) w))
    (fun _ _ _ => test_nn _) (fun w ⟨q,hq⟩ => ⟨q,mem_univ _,(yes hq).ge⟩)).trans ?_
  refine (sum_le_sum (fun q _ => hit_prob F hθ hl 3 _ (nearby_small q)
    (by simpa using hs))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_pos_le k t))
    (cost_nn (bill_nn hl hθ.le) hθ.le _ _ _)

def tripleFee (m s : ℕ) (P Q θ : ℝ) :=
  (m:ℝ)*((m:ℝ)*cost P θ s 3 3) + (m:ℝ)*cost Q θ s 6 3

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
