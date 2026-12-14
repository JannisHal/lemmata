module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Opening

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Independence between disjoint sets of positions amplifies the
one-branch estimate, before the demand for an injective core. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t r : ℕ} {η δ : ℝ} {p : Panel F W s} {i : Fin k} {z : V}
  {w : Draw (Role k t) F} {D : Fin r × Bool → Bank V} {J : Fin r → Family V}

def denyFee (N W : Finset V) (m : ℕ) (D : Fin r × Bool → Bank V) (J : Fin r → Family V)
    (w : Draw (Role k t) F) (i : Fin k) (z : V) :=
  trial (ground N w i) F W m (fun u => test (¬ available D J w i z u))

lemma denyFee_nn (N W : Finset V) (m : ℕ) (D : Fin r × Bool → Bank V) (J : Fin r → Family V)
    (w : Draw (Role k t) F) (i : Fin k) (z : V) :
    0 ≤ denyFee N W m D J w i z := trial_nn fun _ => test_nn _

lemma denyFee_eq {v : Draw (Role k t) F} (hh : ∀ a ∈ arm t i, v a = w a) :
    denyFee N W m D J v i z = denyFee N W m D J w i z := by
  have he : block (arm t i) v = block (arm t i) w :=
    image_congr fun a ha => congrArg Subtype.val (hh a ha)
  have hl (j : Fin (t+1)) : label v (x i j) = label w (x i j) :=
    congrArg Subtype.val (hh _ (in_arm _ _))
  simp only [denyFee,ground,he,available,Allowed,hl]

variable [Nonempty ↥F]

lemma deny_one (p : Panel F W s) (hm : 4*m ≤ s)
    (hr : ∀ j, PairRates F 1 K (J j) η) (hη : 0 ≤ η)
    (hz : ∑ j, load N K (D j) z ≤ δ)
    (hδ : 1000000*η*δ + padFee m s ≤ 1/256) (i : Fin k) (t : ℕ) :
    avg (fun w : Draw (Role k t) F => denyFee N W m D J w i z) ≤ 1-opening t := by
  have hh (w : Draw (Role k t) F) : denyFee N W m D J w i z +
      trial (ground N w i) F W m (fun u => test (available D J w i z u)) = 1 := by
    have he (u) : test (¬available D J w i z u) + test (available D J w i z u) = 1 := by
      by_cases h : available D J w i z u <;> simp [h,test]
    rw [denyFee,← trial_add]
    simp only [he]
    exact trial_const _ (hm.trans p.signal.ge) (hm.trans p.reserve.ge) _
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl (average_opening p hm hr hη hz hδ i t)).trans ?_
  rw [← avg_add]
  simp only [hh,avg_const,le_refl]

theorem owners (p : Panel F W s) (hm : 4*m ≤ s)
    (hr : ∀ j, PairRates F 1 K (J j) η) (hη : 0 ≤ η)
    (hz : ∑ j, load N K (D j) z ≤ δ)
    (hδ : 1000000*η*δ + padFee m s ≤ 1/256) (I : Finset (Fin k)) (t : ℕ) :
    avg (fun w : Draw (Role k t) F => ∏ i ∈ I, denyFee N W m D J w i z) ≤
      (1-opening t)^I.card := by
  induction I using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i I hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    simp_rw [mul_comm (denyFee N W m D J _ i z)]
    refine (average_product (arm t i) (fun w => ∏ j ∈ I, denyFee N W m D J w j z)
      (fun w => denyFee N W m D J w i z) (1-opening t)
      (fun _ => prod_nonneg fun _ _ => denyFee_nn _ _ _ _ _ _ _ _) ?_ ?_).trans
        (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (opening_le t)))
    · intro w v
      apply prod_congr rfl
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      exact denyFee_eq fun a ha => ite_eq_right (disjoint_left.mp (separate hji) ha)
    · intro w
      have he (v : Draw (Role k t) F) : denyFee N W m D J (splice (arm t i) w v) i z =
          denyFee N W m D J v i z := denyFee_eq fun _ ha => ite_eq_left ha
      simp only [he]
      exact deny_one p hm hr hη hz hδ i t

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
