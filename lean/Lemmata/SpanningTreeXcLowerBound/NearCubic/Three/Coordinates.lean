module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Modes

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Marginals and resampling for independent labels on the core. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty ↥F]
variable {Ω : Type} [Fintype Ω] {α : Type} [Fintype α]

omit [DecidableEq V] [Nonempty ↥F] in
lemma avg_sub (f g : Ω → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

omit [DecidableEq V] [Nonempty ↥F] in
lemma avg_not [Nonempty Ω] (P : Ω → Prop) :
    avg (fun x => test (¬ P x)) = 1 - avg (fun x => test (P x)) := by
  have h x : test (¬P x) = 1 - test (P x) := by by_cases he : P x <;> simp [he,test]
  simp only [h,avg_sub,avg_const]

omit [DecidableEq V] in
lemma coordinate (i : I) (f : ↥F → ℝ) :
    avg (fun w : Draw I F => f (w i)) = avg f := by
  have h (w : Draw I F) : f (w i) = ∑ a : ↥F, test (w i = a)*f a := by
    simp [test]
  simp only [h,avg_sum _ (fun (a : ↥F) (w : Draw I F) => test (w i = a)*f a),
    avg_post,marginal,← mul_sum]
  simp [avg,inv_mul_eq_div]

omit [DecidableEq V] in
lemma two_coords (i j : I) (hne : i ≠ j) (f : ↥F → ↥F → ℝ) :
    avg (fun w : Draw I F => f (w i) (w j)) =
      avg (fun a => avg (f a)) := by
  rw [avg_resample {j}]
  have hs (w v : Draw I F) : f (splice {j} w v i) (splice {j} w v j) = f (w i) (v j) := by
    simp [splice,hne]
  simp only [hs,coordinate]
  exact coordinate i (fun a => avg (f a))

omit [DecidableEq V] in
lemma grow (i : I) (P Q : Draw I F → Prop) (β : ℝ)
    (hp : ∀ w v, P w → P (splice {i} w v))
    (hq : ∀ w, P w → β ≤ avg (fun v : Draw I F => test (Q (splice {i} w v)))) :
    avg (fun w => test (P w)) * β ≤ avg (fun w => test (P w ∧ Q w)) := by
  rw [← avg_post,avg_resample {i} (fun w => test (P w ∧ Q w))]
  apply avg_mono
  intro w
  by_cases h : P w
  · rw [yes h,one_mul]
    refine (hq w h).trans (avg_mono fun v => ?_)
    simp [hp w v h]
  · rw [no h,zero_mul]
    exact avg_nn fun _ => test_nn _

omit [Nonempty ↥F] in
lemma avg_trial (N F W : Finset V) (m : ℕ) (f : Ω → Trial V → ℝ) :
    avg (fun w => trial N F W m (f w)) = trial N F W m (fun u => avg (fun w => f w u)) := by
  have hh : avg (fun w => trial N F W m (f w)) =
      (1 / (Fintype.card Ω:ℝ)) * (∑ w, trial N F W m (f w)) := by rw [avg,one_div,inv_mul_eq_div]
  rw [hh,← trial_sum,← trial_scale]
  simp [avg,inv_mul_eq_div]

omit [Nonempty ↥F] in
lemma trial_const (N : Finset V) (hf : 4*m ≤ F.card) (hw : 4*m ≤ W.card) (b : ℝ) :
    trial N F W m (fun _ => b) = b := by
  simp only [FiveLog.trial,layer_const hw,layer_const hf,ber_const]
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
