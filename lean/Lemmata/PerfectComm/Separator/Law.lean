module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Elementary probabilities and first moments for finite real-weight laws. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator.Fast
open Classical

structure Law (Ω : Type) [Fintype Ω] where
  wt : Ω → ℝ
  pos : ∀ i, 0 ≤ wt i
  norm : ∑ i, wt i = 1

namespace Law
variable {Ω A : Type} [Fintype Ω] (μ : Law Ω)

def pr (D : Set Ω) : ℝ := ∑ x, if x ∈ D then μ.wt x else 0

lemma positive (D : Set Ω) : 0 ≤ μ.pr D := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact μ.pos i
  · exact le_rfl

lemma empty : μ.pr ∅ = 0 := by simp [pr]
lemma all : μ.pr Set.univ = 1 := by simp [pr,μ.norm]

lemma mono {D E : Set Ω} (h : D ⊆ E) : μ.pr D ≤ μ.pr E := by
  apply Finset.sum_le_sum
  intro i _
  by_cases a : i ∈ D
  · simp [a,h a]
  · simp only [ite_eq_right a]
    split
    · exact μ.pos _
    · exact le_rfl

lemma union (D E : Set Ω) : μ.pr (D ∪ E) ≤ μ.pr D + μ.pr E := by
  unfold pr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : i ∈ D <;> by_cases b : i ∈ E <;> simp [a,b,μ.pos]

lemma exists_out {D : Set Ω} (h : μ.pr D < 1) : ∃ w, w ∉ D := by
  by_contra! no
  have b := μ.mono (show Set.univ ⊆ D from fun x _ => no x)
  rw [all] at b
  exact h.not_ge b

lemma union_cap [Finite A] (T : Set A) (D : A → Set Ω) {z : ℝ}
    (h : ∀ i ∈ T, μ.pr (D i) ≤ z) :
    μ.pr (⋃ i ∈ T, D i) ≤ T.ncard*z := by
  induction T,T.toFinite using Set.Finite.induction_on with
  | empty => simp [μ.empty]
  | @insert x T nx _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem nx,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact (μ.union _ _).trans (add_le_add (h x (Set.mem_insert _ _))
      (ih fun i hi => h i (Set.mem_insert_of_mem _ hi)))

variable [Fintype A]

lemma union_sum (D : A → Set Ω) :
    μ.pr (⋃ i, D i) ≤ ∑ i, μ.pr (D i) := by
  unfold pr
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have non (i) (_ : i ∈ (Finset.univ : Finset A)) :
      (0:ℝ) ≤ if x ∈ D i then μ.wt x else 0 := by split; exact μ.pos _; exact le_rfl
  split
  · rename_i h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    simpa [hi] using Finset.single_le_sum non (Finset.mem_univ i)
  · exact Finset.sum_nonneg non

lemma card_sum (D : Set A) :
    (∑ i, if i ∈ D then (1:ℝ) else 0) = D.ncard := by
  rw [Finset.sum_boole,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma first_moment (D : A → Set Ω) :
    ∑ i, μ.pr (D i) = ∑ x, μ.wt x * ({i | x ∈ D i}.ncard:ℝ) := by
  unfold pr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← card_sum,Finset.mul_sum]
  simp

lemma markov (D : A → Set Ω) (hA : 0 < Nat.card A) {z : ℝ}
    (h : ∀ i, μ.pr (D i) ≤ z) :
    μ.pr {x | Nat.card A < 3*{i | x ∈ D i}.ncard} ≤ 3*z := by
  let m := (Nat.card A:ℝ)
  have pm : 0 < m := Nat.cast_pos.mpr hA
  apply le_of_mul_le_mul_left _ pm
  calc
    _ ≤ 3*(∑ i, μ.pr (D i)) := by
      rw [μ.first_moment]
      unfold pr
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      split
      · rename_i e
        have le : m ≤ 3*({i | x ∈ D i}.ncard:ℝ) := by
          unfold m
          exact_mod_cast (show Nat.card A < 3*{i | x ∈ D i}.ncard from e).le
        exact (mul_le_mul_of_nonneg_right le (μ.pos x)).trans_eq (by ring)
      · rw [mul_zero]
        have := μ.pos x
        positivity
    _ ≤ 3*(∑ _i : A, z) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by norm_num)
    _ = _ := by simp [m,Nat.card_eq_fintype_card]; ring

end Law
end Lemmata.PerfectComm.Separator.Fast
