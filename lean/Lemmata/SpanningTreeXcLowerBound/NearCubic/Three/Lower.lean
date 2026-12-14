module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Expense

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The public nonnegative rank statement for the layout restriction,
every residual layer and the complete slack matrix. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section

open Filter
variable {n s k t r : ℕ} {L a : ℝ}
set_option exponentiation.threshold 6000
open Lemmata.ExtendedFormulations
open Lemmata.SpanningTreeMinSplit (Tree subtourSlack fullSlack)
variable {H : Finset (Fin n)} {m : ℕ}

def lowerBound (n : ℕ) := ⌊goal n (log n)⌋₊ + 1

lemma Regime.obstruction [NeZero k] (c : Regime n s k t L a) (hh : 3*n ≤ 4*H.card)
    (h : Represents H s k t r) : goal n L < r :=
  lt_of_not_ge fun hr => finite (c.criteria hr) (by have := c.old.shi; omega) h

theorem rank_on_layouts [NeZero k] {I J : Type} {M : I → J → ℝ}
    (c : Regime n s k t (log n) a) (hh : 3*n ≤ 4*H.card)
    (row : ∀ S : Finset (Fin n), S ⊆ H → S.card = s → I)
    (col : Layout n k t → J)
    (he : ∀ t S hs hc, M (row S hs hc) (col t) = subtourSlack t.tree S) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank M := by
  apply le_nonnegativeRank
  intro r C
  let u := fun i (S : Finset (Fin n)) =>
    if h : S ⊆ H ∧ S.card = s then C.left i (row S h.1 h.2) else 0
  have hv : Represents H s k t r := by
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
  have hp : 0 ≤ goal n (log n) := by have := c.old.Lp; unfold goal; positivity
  have hr : ⌊goal n (log n)⌋₊ < r := (Nat.floor_lt hp).mpr (c.obstruction hh hv)
  exact_mod_cast (show lowerBound n ≤ r from hr)

def layoutSlack (s : ℕ) (A : Fin m → Tree n) (k t : ℕ) [NeZero k] :=
  fun (S : BranchingAnchor.Survives s A) (t : Layout n k t) => subtourSlack t.tree S.val

theorem layout_lower [NeZero k] (c : Regime n s k t (log n) a)
    (hm : 4*m ≤ s) (A : Fin m → Tree n) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank (layoutSlack s A k t) := by
  obtain ⟨H,hh,hs⟩ := BranchingAnchor.reserve c.old.spos (by exact_mod_cast c.old.np) hm A
  exact rank_on_layouts c hh (fun S h h' => ⟨S,h',hs S h h'⟩) id (fun _ _ _ _ => rfl)

theorem anchor_lower (c : Regime n s k t (log n) a) (hm : 4*m ≤ s) (A : Fin m → Tree n) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank (BranchingAnchor.residual s A) := by
  have : NeZero k := ⟨c.kpos.ne'⟩
  obtain ⟨H,hh,hs⟩ := BranchingAnchor.reserve c.old.spos (by exact_mod_cast c.old.np) hm A
  exact rank_on_layouts c hh (fun S h h' => ⟨S,h',hs S h h'⟩) Layout.tree (fun _ _ _ _ => rfl)

theorem full_lower (c : Regime n s k t (log n) a) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank (fullSlack n) := by
  have : NeZero k := ⟨c.kpos.ne'⟩
  have hh : 3*n ≤ 4*(univ : Finset (Fin n)).card := by simp; omega
  have hs : 2 ≤ s ∧ s < n := by have := c.old.fits; have := c.old.kpos; have := c.old.shi; omega
  exact rank_on_layouts c hh (fun S _ h => .inl ⟨S,by rw [h]; exact hs⟩)
    Layout.tree (fun _ _ _ _ => rfl)

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
