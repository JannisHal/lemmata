module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.ReadSwitch
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue
namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)
variable [Fintype J] [Fintype E] (D : SubtourFree (Venue J E)) (b : Bool)

def edgeBit (a : Side E) (k : Bool) :=
  oddBit (D.w (pin b a k) (F.target s b a k))

def dissent (a : Side E) (w k : Bool) := mismatch (F.edgeBit s D b a k) (w ^^ !k)

def loss4 (i : E) (w : Bool) := ∑ t, ∑ k, F.dissent s D b (i,t) w k

def rowLoss (w : Cube E) (a : Side E) := F.dissent s D b a (w a.1) (!s a)
def wireLoss (w : Cube E) (a : Side E) := F.dissent s D b a (w a.1) (s a)

lemma split_loss (w : Cube E) :
    (∑ a, F.rowLoss s D b w a) + (∑ a, F.wireLoss s D b w a) =
      ∑ i, F.loss4 s D b i (w i) := by
  rw [← sum_add_distrib,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro i _
  unfold loss4
  refine sum_congr rfl ?_
  intro t _
  simp only [rowLoss,wireLoss,Fintype.sum_bool]
  cases s (i,t) <;> simp [add_comm]

lemma formula (i : E) (w : Bool) :
    let M := F.edgeBit s D b
    F.loss4 s D b i w = votes (M (i,false) false) (M (i,false) true)
      (M (i,true) true) (M (i,true) false) w := by
  simp [loss4,dissent,votes,add_comm]

variable {F s D} (h : Supported (F.net s) D)
include h

lemma majority (i : E) :
    ∃ w, F.loss4 s D b i w ≤ ∑ x, D.loss (node b i x) := by
  classical
  let W := wired h b i
  obtain ⟨w,hw⟩ := switch_vote W.readout
  refine ⟨w,?_⟩
  rw [formula]
  rw [W.sum_deficit] at hw
  simp only [Wired.readout,SubtourFree.count,tile,sum_singleton] at hw
  exact hw

theorem read_all :
    ∃ w, (∑ a, F.rowLoss s D b w a) + (∑ a, F.wireLoss s D b w a) ≤
      ∑ i, ∑ x, D.loss (node b i x) := by
  choose w hw using majority b h
  exact ⟨w,(F.split_loss s D b w).le.trans (sum_le_sum fun i _ => hw i)⟩

omit h
variable (F D) {t : Cube J} (hs : F.P.Signals t s)

lemma same_wire {a c : Side E} (hw : F.P.O.wire a c) :
    F.edgeBit s D b a (s a) = F.edgeBit s D b c (s c) := by
  simp only [edgeBit,target_own,peer,mate_wire b hw,mate_wire b (F.P.O.symm hw)]
  rw [D.symm]

include hs

lemma wire_error (w : Cube E) {a c : Side E} (hw : F.P.O.wire a c)
    (hn : w a.1 ≠ w c.1) :
    1 ≤ F.wireLoss s D b w a + F.wireLoss s D b w c := by
  unfold wireLoss dissent
  rw [F.same_wire D b hw,hs.2 hw]
  unfold mismatch
  split_ifs with h₁ h₂
  · exact (hn (by simpa using h₁.symm.trans h₂)).elim
  all_goals omega

lemma marks_le (w : Cube E) :
    (F.P.O.marks w).card ≤ ∑ a, F.wireLoss s D b w a := by
  let M := F.P.O.marks w
  have hn (i : E) (hi : i ∈ M) : F.P.O.prev i ≠ i := fun h =>
    (F.P.O.mem_marks w i).mp hi (by rw [h])
  have hi : Set.InjOn F.P.O.prev ↑M := by
    intro i hi j hj
    exact F.P.O.unique _ _ (hn i hi) (hn j hj)
  let f := F.wireLoss s D b w
  calc
    M.card = ∑ _ ∈ M, (1:ℕ) := by simp
    _ ≤ ∑ i ∈ M, (f (F.P.O.prev i,true) + f (i,false)) := by
      exact sum_le_sum (fun i h => F.wire_error D b hs w (F.P.O.consecutive (hn i h))
        ((F.P.O.mem_marks w i).mp h).symm)
    _ = (∑ i ∈ M.image F.P.O.prev, f (i,true)) + ∑ i ∈ M, f (i,false) := by
      rw [sum_image hi,sum_add_distrib]
    _ ≤ (∑ i, f (i,true)) + ∑ i, f (i,false) :=
      Nat.add_le_add (sum_le_sum_of_subset (subset_univ _))
        (sum_le_sum_of_subset (subset_univ _))
    _ = ∑ a, f a := by rw [Fintype.sum_prod_type]; simp [sum_add_distrib,add_comm]

end Frame

end FixedHost.Rank.Graphic
