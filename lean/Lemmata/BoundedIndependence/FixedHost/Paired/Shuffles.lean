module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Inputs
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Independent permutations within each slice. The group label never
has to be randomized. For a fixed exceptional row set the bound
multiplies across slices, and the sum of slice sizes is exact.
-/

namespace Layered
open Packing
variable {H : Type} [Fintype H] [DecidableEq H] {l n k : ℕ}

def part (s : Finset (Row H l n)) (z : Slice H l) : Finset (Fin n) :=
  univ.filter fun i => (z,i) ∈ s

lemma totals (s : Finset (Row H l n)) :
    ∑ z, (part s z).card = s.card := by
  have he : (univ.filter (fun j => j ∈ s)) = s := by ext; simp
  conv => rhs; rw [← he,card_filter,Fintype.sum_prod_type]
  simp only [part,card_filter]

def hits (s : Finset (Row H l n)) (B : Color → Finset (Fin n)) :
    Finset (Draws H l n) :=
  Fintype.piFinset fun e => fits (part s e.2) (B e.1)

lemma hits_bound (s : Finset (Row H l n)) (hs : s.card = 2*k)
    (B : Color → Finset (Fin n)) (hB : B ∈ Draw.values n k) :
    (hits s B).card * (n^3)^(2*k) ≤ Fintype.card (Draws H l n) * (k^3)^(2*k) := by
  have hp := prod_le_prod (s := (univ : Finset (Color × Slice H l)))
    (fun e _ => bound (part s e.2) (B e.1))
  have he (c) : (B c).card = k :=
    (mem_powersetCard.mp (Fintype.mem_piFinset.mp hB c)).2
  have hc : ∑ e : Color × Slice H l, (part s e.2).card = 3 * (2*k) := by
    rw [Fintype.sum_prod_type]
    simp [totals,hs,Color]
  rw [hits,Fintype.card_piFinset]
  simp only [prod_mul_distrib,he,Fintype.card_fin,prod_const,card_univ,
    prod_pow_eq_pow_sum,hc,pow_mul n 3,pow_mul k 3] at hp
  simpa only [Draws,Fintype.card_fun] using hp

def dangerous (H : Type) [Fintype H] [DecidableEq H] (l n k : ℕ) :
    Finset (Draws H l n) :=
  ((univ : Finset (Row H l n)).powersetCard (2*k)).biUnion fun s =>
    (Draw.values n k).biUnion fun B => hits s B

abbrev width (H : Type) [Fintype H] (l : ℕ) := 2*l*Fintype.card H

lemma size_bound (H : Type) [Fintype H] [DecidableEq H] (l n k : ℕ) :
    (dangerous H l n k).card * (n^3)^(2*k) ≤ (width H l*n).choose (2*k) *
      ((n.choose k)^3 * (Fintype.card (Draws H l n) * (k^3)^(2*k))) := by
  have he : (Draw.values n k).card = (n.choose k)^3 := by
    simp [Draw.values,Fintype.card_piFinset,card_powersetCard]
  have hs : ((univ : Finset (Row H l n)).powersetCard (2*k)).card =
      (width H l*n).choose (2*k) := by
    simp [card_powersetCard,Row,Slice,Layer,width]
  rw [← he,← hs]
  apply union_bound
  intro s h
  exact union_bound _ _ _ _ (hits_bound s (mem_powersetCard.mp h).2)

lemma unlikely (hn : 0 < n) (hk : 1024*(width H l)^2*k ≤ n) :
    4^k * (dangerous H l n k).card ≤ Fintype.card (Draws H l n) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (n^3)^(2*k))
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (size_bound H l n k)).trans ?_
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ (census _ _ _ hk))
  ring

end Layered

end FixedHost.Rank.Paired
