module

public import Lemmata.RelativeNash.Factors
public import Lemmata.RelativeNash.Skew

@[expose] public section

/-!
A zero diagonal can be replaced by matching pennies without sacrificing the
lower bound on either side. The two lifted actions on each index have the
correct average payoff even when the other bit depends on that index.
The two losses cancel their common transfer term. No extra colors are needed.
-/

noncomputable section

namespace Lemmata.RelativeNash.Binary
open Finset Blocks

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {H : I → I → ℝ} {k : ℕ} {b : ℝ}

omit [DecidableEq I] in
lemma neutral (hH : HardSkew H k b) {p : I → ℝ} (hp : p ∈ distSet I) :
    ∃ i, 0 ≤ avg p (H i) := by
  have he : avg p (vals H p) = 0 := by
    have hh := avg_swap p p H
    have ha : (fun j i => H i j) = fun j i => -H j i :=
      funext fun _ => funext fun _ => hH.skew _ _
    rw [ha] at hh
    simp only [avg, vals, mul_neg, sum_neg_distrib] at hh ⊢
    linarith
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := attained (vals H p)
  exact ⟨i, he.symm.trans_le (avg_le_of_le hp (fun j _ => hi j))⟩

def pennies (H : I → I → ℝ) (x y : I × Bool) : ℝ :=
  if x.1 = y.1 then (if x.2 = y.2 then 1 else -1) else H x.1 y.1

def cost (H : I → I → ℝ) (x y : I × Bool) : ℝ := 1/2 + (-1/2) * pennies H x y

omit [Nonempty I] in
lemma bit (hH : HardSkew H k b) (x y : I × Bool) : cost H x y = 0 ∨ cost H x y = 1 := by
  unfold cost pennies
  split
  · split <;> norm_num
  · rename_i h
    rcases hH.off _ _ h with h | h <;> norm_num [h]

omit [Nonempty I] in
lemma flip_cost (hH : HardSkew H k b) (x y : I × Bool) :
    cost H y (x.1,!x.2) = 1 - cost H x y := by
  obtain ⟨i,c⟩ := x
  obtain ⟨j,d⟩ := y
  by_cases h : i = j
  · subst j
    cases c <;> cases d <;> norm_num [cost, pennies]
  · simp only [cost, pennies, ite_eq_right h, ite_eq_right (Ne.symm h)]
    linarith only [hH.skew j i]

omit [Nonempty I] in
lemma fair (hH : HardSkew H k b) (p : I × Bool → ℝ) (i : I) :
    avg p (pennies H (i,true)) + avg p (pennies H (i,false)) =
      2 * avg (mass p) (H i) := by
  have h (x : I × Bool) :
      pennies H (i,true) x + pennies H (i,false) x = 2 * H i x.1 := by
    obtain ⟨j,d⟩ := x
    by_cases h : i = j
    · subst j
      cases d <;> norm_num [pennies, hH.diag]
    · simp [pennies,h,two_mul]
  simp only [avg, ← sum_add_distrib, ← mul_add, h]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  unfold mass
  rw [Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma local_move (hH : HardSkew H k b) {p : I × Bool → ℝ} (hp : p ∈ distSet (I × Bool))
    {z : ℝ} (hs : z = 0 ∨ (z = b ∧ Small k p)) :
    ∃ i j, avg p (cost H i) ≤ (1-z)/2 ∧ (1+z)/2 ≤ avg p (fun x => cost H x j) := by
  have hi : ∃ i, z ≤ avg (mass p) (H i) := by
    rcases hs with rfl | ⟨rfl,hs⟩
    · exact neutral hH (mass_dist hp)
    obtain ⟨i,hi⟩ := hH.beat _ (mass_dist hp) (mass_small hs)
    exact ⟨i,hi.le⟩
  obtain ⟨i,hi⟩ := hi
  have hx : ∃ x : I × Bool, z ≤ avg p (pennies H x) := by
    by_contra! h
    linarith only [fair hH p i, hi, h (i,true), h (i,false)]
  obtain ⟨x,hx⟩ := hx
  have hc : avg p (cost H x) ≤ (1-z)/2 := by
    unfold cost
    rw [avg_affine hp]
    linarith only [hx]
  refine ⟨x,(x.1,!x.2),hc,?_⟩
  have he : (fun y => cost H y (x.1,!x.2)) =
      fun y => 1 + (-1) * cost H x y := by
    ext y
    rw [flip_cost hH]
    ring
  rw [he, avg_affine hp]
  linarith only [hc]

abbrev Local (I : Type) := I × Bool

/-- Either player can secure half, with an extra b/2 against a sparse opponent. -/
structure Threat {J : Type} [Fintype J] (P : J → J → ℝ) (k : ℕ) (b : ℝ) : Prop where
  bit : ∀ i j, P i j = 0 ∨ P i j = 1
  move : ∀ p : J → ℝ, p ∈ distSet J → ∀ z : ℝ, (z = 0 ∨ (z = b ∧ Small k p)) →
    (∃ i, avg p (P i) ≤ (1-z)/2) ∧ (∃ j, (1+z)/2 ≤ avg p (fun i => P i j))

theorem threat (hH : HardSkew H k b) : Threat (cost H) k b := by
  refine ⟨bit hH, fun p hp z hz => ?_⟩
  obtain ⟨i,j,hi,hj⟩ := local_move hH hp hz
  exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩

end Lemmata.RelativeNash.Binary
