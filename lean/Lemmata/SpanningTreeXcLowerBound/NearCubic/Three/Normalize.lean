module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Slack

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Normalize once over the surviving layer, before the choice of panel. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
open SimpleGraph
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue Tree)
variable {n : ℕ}
open BranchingMean (peak normalized peak_nn peak_norm norm_nn norm_le peak_place supports
  support_size condition on_layer union_inter)
variable {s r k t : ℕ} [NeZero k] {F H S : Finset (Fin n)}

structure Layout (n k t : ℕ) where
  pool : Finset (Fin n)
  points : Draw (Role k t) pool
  inject : Function.Injective (value points)
  owner : Fin n → Fin k

def Layout.tree (t : Layout n k t) := (planted t.inject t.owner).tree

abbrev Right (n k t r : ℕ) := Fin r → Layout n k t → ℝ

def Represents (H : Finset (Fin n)) (s k t r : ℕ) [NeZero k] :=
  ∃ (u : Left n r) (v : Right n k t r), (∀ j S, 0 ≤ u j S) ∧ (∀ j t, 0 ≤ v j t) ∧
    ∀ t, ∀ S ⊆ H, (∑ j, v j t * u j S) = if S.card = s then subtourSlack t.tree S else 0

structure Products (H : Finset (Fin n)) (s : ℕ) (f : Left n r) (v : Right n k t r) : Prop where
  left : ∀ j S, 0 ≤ f j S
  left_le : ∀ j S, f j S ≤ 1
  right : ∀ j t, 0 ≤ v j t
  right_le : ∀ j t, v j t ≤ n
  off : ∀ j S, S ⊆ H → S.card ≠ s → f j S = 0
  eqn : ∀ t, ∀ S ⊆ H, (∑ j, v j t * f j S) =
    if S.card = s then subtourSlack t.tree S else 0

theorem normalize (h : Represents H s k t r) :
    ∃ (f : Left n r) (v : Right n k t r), Products H s f v := by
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

variable {f : Left n r} {v : Right n k t r} {j : Fin r}
lemma Products.one (p : Products H s f v) (t : Layout n k t)
    (h : 0 < v j t) (hs : S ⊆ H) (hz : subtourSlack t.tree S = 0) : f j S = 0 := by
  have hh : v j t * f j S ≤ 0 := by
    refine (single_le_sum (fun i _ => mul_nonneg (p.right i t) (p.left i S)) (mem_univ j)).trans ?_
    rw [p.eqn t S hs,hz,ite_self]
  exact le_antisymm (nonpos_of_mul_nonpos_right hh h) (p.left j S)

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
