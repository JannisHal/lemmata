module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Certificate

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Nonnegative weights mix different precision requirements. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k r : ℕ} {ι : Type} [Fintype ι] {c : ι → ℝ}
    {f g : Fin r → ι → ℝ}

def blend (c : ι → ℝ) (f : Fin r → ι → ℝ) :=
  ∑ j, ∑ t, c t * f j t

lemma blend_nn (hc : ∀ t, 0 ≤ c t) (hf : ∀ j t, 0 ≤ f j t) :
    0 ≤ blend c f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hc _) (hf _ _)

lemma blend_mono (hc : ∀ t, 0 ≤ c t) (h : ∀ j t, f j t ≤ g j t) :
    blend c f ≤ blend c g :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _ _) (hc _)

lemma blend_const (c p : ι → ℝ) (r : ℕ) :
    blend c (fun _ : Fin r => p) = r * (∑ t, c t * p t) := by
  rw [blend,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

lemma blend_add (c : ι → ℝ) (f g : Fin r → ι → ℝ) :
    blend c (fun j t => f j t + g j t) = blend c f + blend c g := by
  simp only [blend,mul_add,sum_add_distrib]

lemma blend_sum (c : ι → ℝ) (f : Fin r → ι → Fin k → ℝ) :
    blend c (fun j t => ∑ i, f j t i) = ∑ i, blend c (fun j t => f j t i) := by
  simp only [blend,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset (Fin k)))]
  rw [sum_comm]

lemma blend_avg {Ω : Type} [Fintype Ω] (c : ι → ℝ) (f : Fin r → ι → Ω → ℝ) :
    avg (fun w => blend c (fun j t => f j t w)) =
      blend c (fun j t => avg (f j t)) := by
  simp only [blend,avg]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro j _
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro t _
  rw [← mul_sum,mul_div_assoc]

lemma blend_trial (N F W : Finset V) (a : ℕ) (c : ι → ℝ)
    (f : Fin r → ι → Trial V → ℝ) :
    trial N F W a (fun u => blend c (fun j t => f j t u)) =
      blend c (fun j t => trial N F W a (f j t)) := by
  unfold blend
  rw [trial_sum _ _ _ _ univ (fun j u => ∑ t, c t * f j t u)]
  apply sum_congr rfl
  intro j _
  rw [trial_sum _ _ _ _ univ (fun t u => c t * f j t u)]
  exact sum_congr rfl fun _ _ => trial_scale _ _ _ _ _ _

lemma blend_bound {Ω : Type} [Fintype Ω] {p : ι → ℝ}
    (hc : ∀ t, 0 ≤ c t) (f : Fin r → ι → Ω → ℝ) (h : ∀ j t, avg (f j t) ≤ p t) :
    avg (fun w => blend c (fun j t => f j t w)) ≤ r * (∑ t, c t * p t) := by
  rw [blend_avg _ f,← blend_const]
  exact blend_mono hc h

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
