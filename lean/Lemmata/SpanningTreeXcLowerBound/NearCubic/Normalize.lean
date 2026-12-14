module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Slack
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Mean
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Normalize with the peak over the entire surviving layer. The right
coefficient at every column is at most n, regardless of how the
support meets the eventual comparison pool.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open SimpleGraph
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue Tree)
variable {n : ℕ}
open BranchingMean (peak normalized peak_nn peak_norm norm_nn norm_le peak_place supports
  support_size condition on_layer union_inter)
variable {s r k : ℕ} [NeZero k] {F H S : Finset (Fin n)}

structure Layout (n k : ℕ) where
  pool : Finset (Fin n)
  points : Draw (Role k) pool
  inject : Function.Injective (value points)
  owner : Fin n → Fin k

def Layout.tree (t : Layout n k) := (planted t.inject t.owner).tree

abbrev Left (n r : ℕ) := Fin r → Finset (Fin n) → ℝ
abbrev Right (n k r : ℕ) := Fin r → Layout n k → ℝ

def Represents (H : Finset (Fin n)) (s k r : ℕ) [NeZero k] :=
  ∃ (u : Left n r) (v : Right n k r), (∀ j S, 0 ≤ u j S) ∧ (∀ j t, 0 ≤ v j t) ∧
    ∀ t, ∀ S ⊆ H, (∑ j, v j t * u j S) = if S.card = s then subtourSlack t.tree S else 0

structure Products (H : Finset (Fin n)) (s : ℕ) (f : Left n r) (v : Right n k r) : Prop where
  left : ∀ j S, 0 ≤ f j S
  left_le : ∀ j S, f j S ≤ 1
  right : ∀ j t, 0 ≤ v j t
  right_le : ∀ j t, v j t ≤ n
  off : ∀ j S, S ⊆ H → S.card ≠ s → f j S = 0
  eqn : ∀ t, ∀ S ⊆ H, (∑ j, v j t * f j S) =
    if S.card = s then subtourSlack t.tree S else 0

lemma slack_le_n (t : Tree n) (S : Finset (Fin n)) : subtourSlack t S ≤ n := by
  have hs : (S.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ S).trans (Fintype.card_fin n).le
  have hh : 0 ≤ ∑ e ∈ S.sym2, edgeValue t e := by
    apply sum_nonneg
    intro e _
    unfold edgeValue Lemmata.ExtendedFormulations.graphIncidence
    split <;> norm_num
  unfold subtourSlack
  linarith

theorem normalize (h : Represents H s k r) :
    ∃ (f : Left n r) (v : Right n k r), Products H s f v := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  let a := fun j (S : Finset (Fin n)) => if S.card = s then u j S else 0
  have ha (j) (S) : 0 ≤ a j S := by unfold a; split; exact hu _ _; exact le_rfl
  have hh t S (hs : S ⊆ H) : (∑ j, v j t * a j S) =
      if S.card = s then subtourSlack t.tree S else 0 := by
    by_cases hc : S.card = s
    · simpa [a,hc] using he t S hs
    · simp [a,hc]
  refine ⟨fun j => normalized (a j) H ∅,fun j t => v j t * peak (a j) H ∅,
    fun j => norm_nn (ha j) _ _,fun j => norm_le (ha j) _ _,
    fun j t => mul_nonneg (hv j t) (peak_nn (ha j) H ∅),?_,?_,?_⟩
  · intro j t
    obtain ⟨Q,hq,hp⟩ := peak_place (a j) H ∅
    rw [hp,empty_union]
    refine (single_le_sum (fun i _ => mul_nonneg (hv i t) (ha i Q)) (mem_univ j)).trans ?_
    rw [hh t Q (hq.trans sdiff_subset)]
    split
    · exact slack_le_n _ _
    · positivity
  · intro j S _ hc
    simp [normalized,a,hc]
  · intro t S hs
    rw [← hh t S hs]
    apply sum_congr rfl
    intro j _
    have hq : S ⊆ H \ (∅ : Finset (Fin n)) := by simpa using hs
    rw [mul_assoc,peak_norm (ha j) hq,empty_union]

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
