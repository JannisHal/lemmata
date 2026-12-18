module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.SideVote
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

/-!
Charge a missing incident guard edge at the corresponding end
of its pentagon. Each unit of deficit at a guard is used once.
-/
def incoming (j : J) := D.w (row b j 1) (guard b (F.R.symm j))
def outgoing (j : J) := D.w (row b j 2) (guard b j)

def polygonCost (j : J) :=
  (∑ x, D.loss (row b j x)) + ((1-F.incoming D b j) + (1-outgoing D b j))

variable {F D s} (h : Supported (F.net s) D)
include h

lemma guard_degree (j : J) :
    D.deg (guard b j) = F.incoming D b (F.R j) + outgoing D b j := by
  classical
  rw [← D.count_eq_deg (S := {row b (F.R j) 1,row b j 2})]
  · rw [SubtourFree.count,sum_insert (by simp),sum_singleton,
      D.symm (guard b j) (row b (F.R j) 1),D.symm (guard b j) (row b j 2)]
    simp [incoming,outgoing]
  · intro y hy
    rw [mem_insert,mem_singleton,or_comm]
    exact (F.net_guard s b j y).mp (h hy)

lemma guard_loss (j : J) :
    D.loss (guard b j) = (1-F.incoming D b (F.R j)) + (1-outgoing D b j) := by
  have h₁ : F.incoming D b (F.R j) ≤ 1 := D.binary _ _
  have h₂ : outgoing D b j ≤ 1 := D.binary _ _
  have h₃ := D.loss_add (guard b j)
  rw [guard_degree b h j] at h₃
  omega

lemma sum_polygonCost :
    (∑ j, F.polygonCost D b j) =
      (∑ j, ∑ x, D.loss (row b j x)) + ∑ j, D.loss (guard b j) := by
  simp only [polygonCost,guard_loss b h,sum_add_distrib]
  rw [Equiv.sum_comp F.R (fun j => 1-F.incoming D b j)]

lemma row_total (j : J) :
    ∃ k, (∑ x, D.loss (row b j x)) +
      ((∑ x, D.w (row b j x) (F.ray s b j x)) + 2*k) = 10 := by
  classical
  have he (x : Fin 5) : D.loss (row b j x) +
      (D.w (row b j x) (F.ray s b j x) + ∑ y, D.w (row b j x) (row b j y)) = 2 := by
    have hh := D.loss_add (row b j x)
    have hd := ((F.all_ok s).row_star b j x).all_sum h
    rw [exit_full,ite_eq_left rfl] at hd
    exact (congrArg (D.loss (row b j x) + ·) hd.symm).trans hh
  have hu := sum_congr (s₁ := univ) rfl fun x _ => he x
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
  obtain ⟨k,hk⟩ := D.double_edges (univ.image (row b j))
  have hi : Function.Injective (row (E := E) b j) := by intro _ _ he; simpa using he
  simp only [SubtourFree.count,sum_image hi.injOn] at hk
  rw [hk] at hu
  exact ⟨k,hu⟩

omit h in
lemma ring_sum (F : Frame J E X) (s : Side E → Bool) (D : SubtourFree (Venue J E)) (j : J) :
    (∑ x, D.w (row b j x) (F.ray s b j x)) =
      (∑ c : Color, D.w (row b j (slot c)) (F.ray s b j (slot c))) +
        (F.incoming D b j + outgoing D b j) := by
  let f := fun x => D.w (row b j x) (F.ray s b j x)
  have he : (∑ x, f x) = (∑ c : Color, f (slot c)) + (f 1 + f 2) := by
    have hu : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
    have hc : (univ : Finset Color) = {0,1,2} := by decide
    rw [hu,hc]
    simp [slot,sum_insert]
    omega
  simpa only [f,ray_one,ray_two,incoming,outgoing] using he

omit h in
lemma public_bit (F : Frame J E X) (s : Side E → Bool) (D : SubtourFree (Venue J E))
    (j : J) (c : Color) :
    F.edgeBit s D b (F.P.atRow j c) (!s (F.P.atRow j c)) =
      oddBit (D.w (row b j (slot c)) (F.ray s b j (slot c))) := by
  rw [edgeBit,target_row,contact,Plan.row_at,Plan.color_at,ray_slot,D.symm]

lemma row_even {j : J} (hj : F.polygonCost D b j = 0) :
    parity univ (fun c => F.edgeBit s D b (F.P.atRow j c) (!s (F.P.atRow j c))) =
      false := by
  obtain ⟨k,hk⟩ := row_total b h j
  rw [ring_sum] at hk
  unfold polygonCost at hj
  have ha : F.incoming D b j ≤ 1 := D.binary _ _
  have hb : outgoing D b j ≤ 1 := D.binary _ _
  simp only [parity,public_bit,bit_toNat,decide_eq_false_iff_not]
  rw [sum_parity (g := fun c => D.w (row b j (slot c)) (F.ray s b j (slot c))) (by simp)]
  omega

end Frame

end FixedHost.Rank.Graphic
