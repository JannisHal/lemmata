module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Trials

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Choose trials without replacement of the core. Retain a bound
on the total weighted error over all branches. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {M : ι → Finset V}
  {fail : ι → Trial V → ℝ} {deny : ι → V → Trial V → Prop}
  {e : ι → ℝ} {b : ι → V → ℝ} {α : ℝ}

omit [DecidableEq ι] in
lemma greedy_step (U : Finset V) (i : ι) (t : V → ℝ)
    (hn : ∀ z, 0 ≤ t z) (he : trial (M i) F W a (fail i) ≤ e i)
    (hb : ∀ z, trial (M i) F W a (fun R => test (deny i z R)) ≤ b i z) :
    trial (M i) F W a (fun R => fail i R + ∑ z ∈ U, t z * test (deny i z R)) ≤
      e i + ∑ z ∈ U, b i z * t z := by
  rw [trial_add,trial_sum _ _ _ _ U (fun z R => t z * test (deny i z R))]
  refine add_le_add he (sum_le_sum ?_)
  intro z _
  rw [trial_scale,mul_comm (b i z)]
  exact mul_le_mul_of_nonneg_left (hb z) (hn z)

theorem greedy (hf : 4*a ≤ F.card) (hw : 4*a ≤ W.card)
    (hfail : ∀ i R, 0 ≤ fail i R)
    (he : ∀ i, trial (M i) F W a (fail i) ≤ e i)
    (hb : ∀ i z, trial (M i) F W a (fun R => test (deny i z R)) ≤ b i z)
    (ha : α ≤ 1)
    (h : (∑ i ∈ I, e i) + (∑ z ∈ U, ∏ i ∈ I, b i z) < α) :
    ∃ R : ι → Trial V, (∀ i ∈ I, Fits (M i) F W a (R i)) ∧
      (∑ i ∈ I, fail i (R i)) < α ∧ ∀ z ∈ U, ∃ i ∈ I, ¬deny i z (R i) := by
  have hn (i) (z) : 0 ≤ b i z := (trial_nn (fun _ => test_nn _)).trans (hb i z)
  induction I using Finset.induction_on generalizing U α with
  | empty =>
    simp only [sum_empty,prod_empty,sum_const,nsmul_eq_mul,mul_one,zero_add] at h
    have hu : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (show U.card < 1 by exact_mod_cast h.trans_le ha)))
    rw [hu,card_empty,Nat.cast_zero] at h
    exact ⟨fun _ => ⟨∅,∅,∅⟩,by simp [hu,h]⟩
  | @insert i I hi ih =>
    let t := fun z => ∏ j ∈ I, b j z
    have ht z : 0 ≤ t z := prod_nonneg (fun j _ => hn j z)
    have hh := greedy_step U i t ht (he i) (hb i)
    rw [sum_insert hi] at h
    simp only [prod_insert hi] at h
    obtain ⟨Y,hy,hc⟩ := trial_pick hf hw (hh.trans_lt (show e i + (∑ z ∈ U, b i z * t z)
      < α - ∑ j ∈ I, e j by unfold t; linarith))
    let G := U.filter (fun z => deny i z Y)
    have hr : (∑ j ∈ I, e j) + (∑ z ∈ G, ∏ j ∈ I, b j z) < α - fail i Y := by
      have hh' : (∑ z ∈ G, t z) = ∑ z ∈ U, t z * test (deny i z Y) := by
        simp [G,sum_filter,test]
      change (∑ j ∈ I, e j) + (∑ z ∈ G, t z) < _
      rw [hh']
      linarith
    obtain ⟨R,hr',hs,hg⟩ := ih ((sub_le_self _ (hfail i Y)).trans ha) hr
    let R' := fun j => if j = i then Y else R j
    have hnew (j) (hj : j ∈ I) : R' j = R j :=
      ite_eq_right (fun h' : j = i => hi (h' ▸ hj))
    refine ⟨R',?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [R'] using hy
      · rw [hnew j hj]
        exact hr' j hj
    · rw [sum_insert hi,show R' i = Y from ite_eq_left rfl,
        sum_congr rfl (fun j hj => congrArg (fail j) (hnew j hj))]
      linarith
    · intro z hz
      by_cases hd : deny i z Y
      · obtain ⟨j,hj,hz'⟩ := hg z (mem_filter.mpr ⟨hz,hd⟩)
        exact ⟨j,mem_insert_of_mem hj,by rwa [hnew j hj]⟩
      · exact ⟨i,mem_insert_self _ _,by simpa [R'] using hd⟩

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
