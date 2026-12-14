module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Draw

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
A family of choices with density above 2^(-K) fixes fewer than K bits.
The proof uses finite cardinalities and real averages.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section

variable {ι β : Type} [Fintype ι] [Fintype β]

lemma avg_comm (f : ι → β → ℝ) :
    avg (fun i => avg (fun j => f i j)) = avg (fun j => avg (fun i => f i j)) := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm,div_right_comm]

lemma avg_one [Nonempty ι] {f : ι → ℝ} {a : ℝ} (h : ∀ i, f i = a) : avg f = a := by
  rw [funext h,avg_const]

lemma test_mono {P Q : Prop} (h : P → Q) : test P ≤ test Q := by
  by_cases hp : P
  · rw [yes hp,yes (h hp)]
  · rw [no hp]
    exact test_nn _

lemma test_both (P Q : Prop) : test (P ∧ Q) = test P * test Q := by
  by_cases hp : P <;> simp [test,hp]

omit [Fintype ι] in
lemma test_count (A : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ i ∈ A, test (p i)) = ((A.filter p).card:ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [test,h]

lemma avg_test (p : ι → Prop) [DecidablePred p] :
    avg (fun x => test (p x)) = ((univ.filter p).card:ℝ)/Fintype.card ι := by
  rw [avg,test_count]

variable {d K : ℕ}
abbrev Bits (d : ℕ) := Finset (Fin d)
def locks (A : Bits d → Prop) :=
  univ.filter (fun i : Fin d => ∀ X Y, A X → A Y → (i ∈ X ↔ i ∈ Y))

lemma lock_count (A : Bits d → Prop) :
    (univ.filter A).card ≤ 2^(d-(locks A).card) := by
  have hh : (univ.filter A).card ≤ ((univ \ locks A).powerset).card := by
    refine card_le_card_of_injOn (fun X => X \ locks A) ?_ ?_
    · intro X _
      exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    · intro X hX Y hY h
      ext i
      by_cases hl : i ∈ locks A
      · exact (mem_filter.mp hl).2 X Y (mem_filter.mp hX).2 (mem_filter.mp hY).2
      · have hm : i ∈ X \ locks A ↔ i ∈ Y \ locks A := by rw [show X \ locks A = Y \ locks A from h]
        simpa [hl] using hm
  rwa [card_powerset,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hh

lemma small_cube (A : Bits d → Prop) (h : K ≤ (locks A).card) :
    avg (fun X => test (A X)) ≤ (1/2:ℝ)^K := by
  have hc : (locks A).card ≤ d := by simpa using card_le_univ (locks A)
  have hx := Nat.mul_le_mul_right (2^K) (lock_count A)
  have hh : (univ.filter A).card * 2^K ≤ 2^d := hx.trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  rw [avg_test,Fintype.card_finset,Fintype.card_fin,one_div,inv_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hh

theorem cube_failure (hd : 0 < d) (K : ℕ) (A : Bits d → Prop) (miss : Bits d → Fin d → Prop)
    (h : ∀ X i, A X → miss X i → ∀ Y, A Y → (i ∈ X ↔ i ∈ Y)) :
    avg (fun X => avg (fun i => test (A X ∧ miss X i))) ≤
      avg (fun X => test (A X)) * (K/(d:ℝ)) + (1/2:ℝ)^K := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hn := avg_nn (fun X => test_nn (A X))
  rcases le_total K (locks A).card with hk|hk
  · refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg hn (by positivity : (0:ℝ) ≤ K/(d:ℝ))))
    refine le_trans ?_ (small_cube A hk)
    apply avg_mono
    intro X
    exact (avg_mono (fun i => test_mono (fun h : A X ∧ miss X i => h.1))).trans
      (avg_const (test (A X))).le
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ (1/2)^K))
    rw [← avg_post]
    apply avg_mono
    intro X
    by_cases hx : A X
    · rw [yes hx,one_mul,avg_test,Fintype.card_fin]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      refine le_trans (card_le_card ?_) hk
      intro i hi
      have hh := (mem_filter.mp hi).2.2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro Y Z hy hz
      exact (h X i hx hh Y hy).symm.trans (h X i hx hh Z hz)
    · simp only [hx,false_and,no (not_false : ¬False),avg_const,zero_mul,le_refl]

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
