module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Pairs

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Averaging the actual switch, without charging the entire union of
backup rules on each pair. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k : ℕ} {L : Family V} {η : ℝ}

def Used (D : Bank V) (v z : V) (R : Finset V) :=
  v ∈ D.active ∧ z ∈ D.get v R

lemma used_le (D : Bank V) (v z : V) (R : Finset V) :
    test (Used D v z R) ≤ test (z ∈ D.lead R) +
      ∑ x ∈ D.lead R ∩ D.active, test (v = x) * test (z ∈ D.alt x R) := by
  have hn (x : V) (_ : x ∈ D.lead R ∩ D.active) :
      0 ≤ test (v = x) * test (z ∈ D.alt x R) := mul_nonneg (test_nn _) (test_nn _)
  by_cases h : Used D v z R
  · obtain ⟨hv,hm⟩ := h
    by_cases hx : v ∈ D.lead R
    · rw [Bank.get,ite_eq_left hx] at hm
      refine (test_le _).trans (le_add_of_nonneg_of_le (test_nn _) (le_trans ?_
        (single_le_sum hn (mem_inter.mpr ⟨hx,hv⟩))))
      rw [yes rfl,yes hm,one_mul]
    · rw [Bank.get,ite_eq_right hx] at hm
      exact (test_le _).trans (le_add_of_le_of_nonneg (yes hm).ge (sum_nonneg hn))
  · rw [no h]
    exact add_nonneg (test_nn _) (sum_nonneg hn)

def useCharge (D : Bank V) (L : Family V) (i : Fin k) (z : V)
    (w : Draw (Role k) F) (R : Finset V) :=
  test (special L i w) * test (Used D (label w (x i)) z R)

lemma useCharge_nn (D : Bank V) (L : Family V) (i : Fin k) (z : V)
    (w : Draw (Role k) F) (R : Finset V) : 0 ≤ useCharge D L i z w R :=
  mul_nonneg (test_nn _) (test_nn _)

variable [Nonempty ↥F]

lemma use_at (h : PairRates F k K L η) (D : Bank V) (i : Fin k) (z : V) (R : Finset V) :
    avg (fun w : Draw (Role k) F => useCharge D L i z w R) ≤ η * costAt K D R z := by
  by_cases he : D.active = ∅
  · simp [useCharge,Used,he,costAt,test,avg_const]
  rw [costAt,ite_eq_right he,mul_add]
  let f := fun v (w : Draw (Role k) F) =>
    test (special L i w) * test (label w (x i) = v) * test (z ∈ D.alt v R)
  have ht (w : Draw (Role k) F) : useCharge D L i z w R ≤
      test (special L i w)*test (z ∈ D.lead R) + ∑ v ∈ D.lead R ∩ D.active, f v w := by
    have hh := mul_le_mul_of_nonneg_left (used_le D (label w (x i)) z R) (test_nn (special L i w))
    rw [mul_add,mul_sum] at hh
    simpa only [useCharge,f,mul_assoc] using hh
  refine (avg_mono ht).trans ?_
  rw [avg_add,avg_post,avg_sum _ f,mul_sum]
  refine add_le_add ?_ (sum_le_sum ?_)
  · rw [← mul_assoc η,mul_comm η]
    exact mul_le_mul_of_nonneg_right (h.both i) (test_nn _)
  · intro v _
    unfold f
    rw [avg_post]
    exact mul_le_mul_of_nonneg_right (h.given i v) (test_nn _)

lemma use_mean (h : PairRates F k K L η) (N : Finset V) (D : Bank V) (i : Fin k) (z : V) :
    avg (fun w : Draw (Role k) F => ber N (7/8) (useCharge D L i z w)) ≤ η * load N K D z := by
  rw [ber_swap_avg,load,← ber_scale]
  exact ber_mono (by norm_num) (by norm_num) fun R _ => use_at h D i z R

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
