module

public import Lemmata.TspBounds.Weighted.Board
public import Lemmata.TspBounds.Common.Shuffle

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A union bound rules out nontrivial cuts in the row-list incidence
graph. We use only the incidences in colours zero and one. -/
noncomputable section
namespace TspWeighted
open Finset TspCount Filter
open FixedHost.Rank (Cube)
open scoped BigOperators
variable {l n : ℕ}

def Connected (w : Wiring l n) : Prop :=
  ∀ f : Name n → Prop, (∀ r c d, f (label w (r,c)) ↔ f (label w (r,d))) →
    ∀ a b, f a ↔ f b

abbrev Pattern (n : ℕ) := Cube (Fin n)

def goodWeights (n : ℕ) := (range n).filter (0 < ·)
def patterns (n k : ℕ) := univ.filter fun p : Pattern n => ones p = k

def matchLayer (p q : Pattern n) (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  if (p ∘ σ.symm) ∘ τ = q then 1 else 0
def matchesAll (p q : Pattern n) (w : Wiring l n) :=
  ∏ j, matchLayer p q (w 0 j) (w 1 j)
def penalty (w : Wiring l n) :=
  ∑ k ∈ goodWeights n, ∑ p ∈ patterns n k, ∑ q ∈ patterns n k, matchesAll p q w

lemma matches_nn (p q : Pattern n) (w : Wiring l n) : 0 ≤ matchesAll p q w :=
  prod_nonneg fun _ _ => by unfold matchLayer; split <;> norm_num

lemma penalty_nn (w : Wiring l n) : 0 ≤ penalty w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => matches_nn _ _ _

lemma detected (w : Wiring l n) (hl : 0 < l) (p q : Pattern n)
    (h : ∀ j, (p ∘ (w 0 j).symm) ∘ (w 1 j) = q)
    (hk : ones p ∈ goodWeights n) : 1 ≤ penalty w := by
  let j : Level l := (⟨0,hl⟩,false,0)
  have he : ones q = ones p := by
    rw [← h j,amp_invariant,amp_invariant]
  have hs : matchesAll p q w = 1 := by simp [matchesAll,matchLayer,h]
  rw [← hs]
  refine le_trans ?_ (single_le_sum
    (f := fun k => ∑ a ∈ patterns n k, ∑ b ∈ patterns n k, matchesAll a b w)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => matches_nn _ _ _) hk)
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ b ∈ patterns n (ones p), matchesAll a b w)
    (fun _ _ => sum_nonneg fun _ _ => matches_nn _ _ _) (show p ∈ patterns n (ones p) by
      simp [patterns]))
  exact single_le_sum (f := fun b => matchesAll p b w)
    (fun _ _ => matches_nn _ _ _) (by simp [patterns,he])

lemma constant_outside (p : Pattern n) (h : ones p ∉ goodWeights n) (a b : Fin n) : p a = p b := by
  let S := univ.filter fun i => p i = true
  have hs : S.card ≤ n := by simpa [S,ones] using ones_le p
  have he : S = ∅ ∨ S = univ := by
    by_cases hz : S.card = 0
    · exact .inl (card_eq_zero.mp hz)
    · right
      have hh : ¬ S.card < n := fun hu => h (mem_filter.mpr ⟨mem_range.mpr hu,Nat.pos_of_ne_zero hz⟩)
      exact eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
  have ht (i) : p i = true ↔ i ∈ S := by simp [S]
  exact Bool.eq_iff_iff.mpr (by rw [ht,ht]; rcases he with he | he <;> simp [he])

theorem connected (w : Wiring l n) (hl : 0 < l) (h : penalty w < 1) : Connected w := by
  classical
  intro f hf a b
  let p (c : Color) (i : Fin n) := decide (f (c,i))
  have he (j) : (p 0 ∘ (w 0 j).symm) ∘ (w 1 j) = p 1 := by
    funext i
    have hh := hf (j,w 1 j i) 0 1
    simp only [label,Equiv.symm_apply_apply] at hh
    simp [p,hh]
  have hu : ones (p 0) ∉ goodWeights n := fun hk => h.not_ge (detected w hl _ _ he hk)
  let j : Level l := (⟨0,hl⟩,false,0)
  let idx (v : Name n) := (w 0 j).symm (w v.1 j v.2)
  have h₀ (v : Name n) : f v ↔ f (0,idx v) := by
    simpa [idx,label] using hf (j,w v.1 j v.2) v.1 0
  rw [h₀ a,h₀ b]
  simpa [p] using Bool.eq_iff_iff.mp (constant_outside _ hu (idx a) (idx b))

end TspWeighted
