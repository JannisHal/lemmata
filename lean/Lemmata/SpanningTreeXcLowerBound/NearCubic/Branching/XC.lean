module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Graph
public import Lemmata.SpanningTreeXcLowerBound.Bridge

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
End-to-end unrestricted extension complexity, using the public Lemmata
definitions of the complete graph spanning tree polytope and xc.
-/

namespace BranchingXC
open Finset Filter Real BranchingScale BranchingFinite BranchingGraph
open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit
open Lemmata.SpanningTreeXcLowerBound (rank_le_xc)
noncomputable section

variable {n s k r : ℕ} {L l : ℝ}

lemma subtour_size (c : Scale n s k L l) : 2 ≤ s ∧ s < n := by
  have hm : 16*(2*s) ≤ n := by exact_mod_cast c.bmax
  have hs := c.fits
  have hk := c.kpos
  omega

def projectLeft (F : NonnegativeFactorization (fullSlack n) r)
    (j : Fin r) (S : Finset (Fin n)) :=
  if h : 2 ≤ S.card ∧ S.card < n then F.left j (.inl ⟨S,h⟩) else 0

lemma restrict (c : Scale n s k L l) (F : NonnegativeFactorization (fullSlack n) r) :
    Represents (univ : Finset (Fin n)) s k r := by
  refine ⟨projectLeft F,fun j t => F.right j (tree t),?_,fun j t => F.right_nonneg j _,?_⟩
  · intro j S _
    unfold projectLeft
    split
    · exact F.left_nonneg _ _
    · exact le_rfl
  · intro S hS t
    have hn : 2 ≤ S.card ∧ S.card < n := by
      rw [(mem_powersetCard.mp hS).2]
      exact subtour_size c
    rw [← actual_slack t S]
    change fullSlack n (.inl ⟨S,hn⟩) (tree t) = _
    rw [F.reconstruct]
    exact sum_congr rfl fun _ _ => by rw [projectLeft,dite_eq_left hn]

/-- The natural number immediately above the real lower bound. -/
def lowerBound (n : ℕ) := ⌊(n:ℝ)^3 / (log n)^17⌋₊ + 1

lemma rank_at_scale (c : Scale n s k (log n) l) :
    (lowerBound n : ℕ∞) ≤ nonnegativeRank (fullSlack n) := by
  apply le_nonnegativeRank
  intro r F
  have hh : 3*n ≤ 4*(univ : Finset (Fin n)).card := by simp; omega
  have h := c.obstruction (Fintype.card_fin _) univ hh (restrict c F)
  have hp : 0 ≤ target n (log n) := by have := c.Lp; unfold target; positivity
  have hr : ⌊target n (log n)⌋₊ < r := (Nat.floor_lt hp).mpr h
  exact_mod_cast (show lowerBound n ≤ r from hr)

/-- Full slack, with every subtour and nonnegativity row, on actual trees. -/
theorem nonnegative_rank : ∀ᶠ n : ℕ in atTop,
    (lowerBound n : ℕ∞) ≤ nonnegativeRank (fullSlack n) := by
  filter_upwards [eventually_scale] with n c
  exact rank_at_scale c

/-- The geometric lower bound. The extension may use arbitrary affine maps,
an arbitrary affine subspace and any finite number of auxiliary variables. -/
theorem extension_complexity : ∀ᶠ n : ℕ in atTop,
    ((⌊(n:ℝ)^3 / (log n)^17⌋₊ + 1 : ℕ) : ℕ∞) ≤ xc (spanningTreePolytope (Fin n)) := by
  filter_upwards [nonnegative_rank,eventually_ge_atTop 3] with n h hn
  exact h.trans (rank_le_xc n hn)

/-- The same statement for the inequality count in each actual extension. -/
theorem exact_extensions : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    HasExtension (spanningTreePolytope (Fin n)) r → (n:ℝ)^3 / (log n)^17 < r := by
  filter_upwards [extension_complexity] with n h
  intro r he
  have ht := h.trans (xc_le_iff.mpr he)
  have hn : ⌊(n:ℝ)^3 / (log n)^17⌋₊ + 1 ≤ r := by exact_mod_cast ht
  refine (Nat.lt_floor_add_one _).trans_le ?_
  exact_mod_cast hn

/-- In particular the gain over n^2 log n tends to infinity. -/
theorem growing_gain (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    HasExtension (spanningTreePolytope (Fin n)) r → C*(n:ℝ)^2*log n < r := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_scale,exact_extensions,ht.eventually (eventually_ge_atTop C)]
    with n c h hc
  intro r he
  refine lt_of_le_of_lt ?_ (h r he)
  have hn := c.np
  have hl := c.Lp
  have hb : C*(log n)^18 ≤ n := calc
    _ ≤ (log n)*(log n)^18 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (log n)^19 := by ring
    _ ≤ _ := by simpa using c.dom (x := 1) (by norm_num) (by decide : 19 ≤ 19)
  field_simp
  linarith

end
end BranchingXC

end Lemmata.SpanningTreeXcLowerBound
