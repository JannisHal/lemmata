module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Expense

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Rank lower bounds for the layout submatrix, the full residual
layer after adversarial deletion, and the complete public slack. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open Filter
variable {n s k r : ℕ} {L : ℝ}
set_option exponentiation.threshold 2500
open Lemmata.ExtendedFormulations
open Lemmata.SpanningTreeMinSplit (Tree subtourSlack fullSlack)
variable {H : Finset (Fin n)} {m : ℕ}

def lowerBound (n : ℕ) := ⌊goal n (log n)⌋₊ + 1

lemma Large.obstruction [NeZero k] (c : Large n s k L) (hh : 3*n ≤ 4*H.card)
    (h : Represents H s k r) : goal n L < r :=
  lt_of_not_ge fun hr => finite (c.criteria hr) (by have := c.shi; omega) h

theorem rank_on_layouts [NeZero k] {I J : Type} {M : I → J → ℝ}
    (c : Large n s k (log n)) (hh : 3*n ≤ 4*H.card)
    (row : ∀ S : Finset (Fin n), S ⊆ H → S.card = s → I)
    (col : Layout n k → J)
    (he : ∀ t S hs hc, M (row S hs hc) (col t) = subtourSlack t.tree S) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank M := by
  apply le_nonnegativeRank
  intro r C
  let u := fun i (S : Finset (Fin n)) =>
    if h : S ⊆ H ∧ S.card = s then C.left i (row S h.1 h.2) else 0
  have hv : Represents H s k r := by
    refine ⟨u,fun i t => C.right i (col t),?_,fun i t => C.right_nonneg _ _,?_⟩
    · intro i S
      unfold u
      split
      · exact C.left_nonneg _ _
      · exact le_rfl
    · intro t S hs
      by_cases hc : S.card = s
      · rw [ite_eq_left hc,← he t S hs hc,C.reconstruct]
        apply sum_congr rfl
        intro i _
        unfold u
        rw [mul_comm,dite_eq_left (And.intro hs hc)]
      · simp [u,hc]
  have hp : 0 ≤ goal n (log n) := by have := c.Lp; unfold goal; positivity
  have hr : ⌊goal n (log n)⌋₊ < r := (Nat.floor_lt hp).mpr (c.obstruction hh hv)
  exact_mod_cast (show lowerBound n ≤ r from hr)

def layoutSlack (s : ℕ) (A : Fin m → Tree n) (k : ℕ) [NeZero k] :=
  fun (S : BranchingAnchor.Survives s A) (t : Layout n k) => subtourSlack t.tree S.val

theorem layout_lower [NeZero k] (c : Large n s k (log n))
    (hm : 4*m ≤ s) (A : Fin m → Tree n) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank (layoutSlack s A k) := by
  obtain ⟨H,hh,hs⟩ := BranchingAnchor.reserve c.spos (by exact_mod_cast c.np) hm A
  exact rank_on_layouts c hh (fun S h h' => ⟨S,h',hs S h h'⟩) id (fun _ _ _ _ => rfl)

theorem anchor_lower (c : Large n s k (log n)) (hm : 4*m ≤ s) (A : Fin m → Tree n) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank (BranchingAnchor.residual s A) := by
  have : NeZero k := ⟨c.kpos.ne'⟩
  obtain ⟨H,hh,hs⟩ := BranchingAnchor.reserve c.spos (by exact_mod_cast c.np) hm A
  exact rank_on_layouts c hh (fun S h h' => ⟨S,h',hs S h h'⟩) Layout.tree (fun _ _ _ _ => rfl)

theorem full_lower (c : Large n s k (log n)) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank (fullSlack n) := by
  have : NeZero k := ⟨c.kpos.ne'⟩
  have hh : 3*n ≤ 4*(univ : Finset (Fin n)).card := by simp; omega
  have hs : 2 ≤ s ∧ s < n := by have := c.fits; have := c.kpos; have := c.shi; omega
  exact rank_on_layouts c hh (fun S _ h => .inl ⟨S,by rw [h]; exact hs⟩)
    Layout.tree (fun _ _ _ _ => rfl)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
