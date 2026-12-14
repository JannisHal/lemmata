module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Dense

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! We couple a mask on the whole vertex set to a mask on the
complement of the arm. The large factor is used only in upper bounds. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {f : Finset V → ℝ}

lemma avoid_upper (N S : Finset V) (hn : ∀ R, 0 ≤ f R) :
    ber (N \ S) (7/8) f ≤ 8^S.card * ber N (7/8) f := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    rw [sdiff_insert,card_insert_of_notMem hz,pow_succ']
    refine (ber_erase_le _ _ hn).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

lemma avoid_one (N : Finset V) (z : V) (hn : ∀ R, 0 ≤ f R) :
    ber N (7/8) (fun R => if z ∈ R then 0 else f R) ≤ ber (N.erase z) (7/8) f := by
  have he : ber (N.erase z) (7/8) (fun R => if z ∈ R then 0 else f R) ≤
      ber (N.erase z) (7/8) f :=
    ber_mono (by norm_num) (by norm_num) fun R _ => by split <;> first | exact hn _ | exact le_rfl
  by_cases hz : z ∈ N
  · conv => lhs; rw [← insert_erase hz,ber_insert (notMem_erase _ _)]
    simp only [mem_insert_self,ite_true,ber_const]
    linarith [ber_nonneg (G := N.erase z) (p := 7/8) (f := f)
      (by norm_num) (by norm_num) fun _ _ => hn _]
  · rw [erase_eq_of_notMem hz] at he ⊢
    exact he

lemma avoid_lower (N S : Finset V) (hn : ∀ R, 0 ≤ f R) :
    ber N (7/8) (fun R => if Disjoint R S then f R else 0) ≤ ber (N \ S) (7/8) f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert z S hz ih =>
    rw [sdiff_insert]
    have he (R : Finset V) : (if Disjoint R (insert z S) then f R else 0) =
        (if Disjoint R S then if z ∈ R then 0 else f R else 0) := by
      by_cases hm : z ∈ R <;> simp [hm,disjoint_insert_right]
    simp only [he]
    refine (ih (f := fun R => if z ∈ R then 0 else f R) ?_).trans (avoid_one _ _ hn)
    intro R
    split
    · exact le_rfl
    · exact hn _

lemma trial_upper (N S F W : Finset V) (m : ℕ) {f : Trial V → ℝ} (hn : ∀ u, 0 ≤ f u) :
    trial (N \ S) F W m f ≤ 8^S.card * trial N F W m f :=
  avoid_upper N S (fun _ => layer_nonneg fun _ _ => layer_nonneg fun _ _ => hn _)

lemma trial_lower (N S F W : Finset V) (m : ℕ) (P : Trial V → Prop) :
    trial N F W m (fun u => test (Disjoint u.mask S ∧ P u)) ≤
      trial (N \ S) F W m (fun u => test (P u)) := by
  refine le_trans ?_ (avoid_lower N S (f := fun R =>
    layer F (4*m) (fun J => layer W (4*m) (fun T => test (P ⟨R,J,T⟩))))
    fun _ => layer_nonneg fun _ _ => layer_nonneg fun _ _ => test_nn _)
  apply ber_mono (by norm_num) (by norm_num)
  intro R _
  by_cases h : Disjoint R S
  · simp [h]
  · simp [h,test,layer]

lemma joint_miss (N : Finset V) (z v : V) :
    1/64 ≤ ber N (7/8) (fun R => test (z ∉ R ∧ v ∉ R)) := by
  let f := fun R : Finset V => test (z ∉ R ∧ v ∉ R)
  have hh : (1:ℝ) - 7/8 ≤ ber (N.erase z) (7/8) f := by
    have he : 1 ≤ ber (N.erase z) (7/8) (fun R => f R + test (v ∈ R)) := by
      refine (ber_const _ _ _).ge.trans (ber_mono (by norm_num) (by norm_num) ?_)
      intro R hr
      have hn : z ∉ R := fun hz => notMem_erase _ _ (hr hz)
      by_cases hm : v ∈ R <;> simp [f,test,hn,hm]
    rw [ber_plus] at he
    linarith [ber_hit (N.erase z) v]
  change 1/64 ≤ ber N (7/8) f
  linarith [ber_erase_le N z (f := f) (fun _ => test_nn _)]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
