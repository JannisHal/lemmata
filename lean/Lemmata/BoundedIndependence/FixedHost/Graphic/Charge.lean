module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Points
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue
namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)
variable [DecidableEq J] [Fintype E] {p : Equiv.Perm J} {g : ℕ}

/-!
Place one unit on each city, and charge changed guards and loose
switches at rate g. The first vertex of a switch stores the charge
for all its loose ends.
-/
def toll (p : Equiv.Perm J) : Venue J E → ℕ
  | (_, .inl (i,x)) => if x = 0 then F.P.O.ends i else 0
  | (_, .inr (.inl _)) => 0
  | (_, .inr (.inr j)) => changed p F.R j

def weight (p : Equiv.Perm J) (g : ℕ) (u : Venue J E) := 1 + g*F.toll p u

variable [Fintype J]

lemma toll_sum (p : Equiv.Perm J) :
    (∑ u, F.toll p u) = 4*F.P.O.heads.card + 2*(∑ i, changed p F.R i) := by
  rw [Venue.sums,Fintype.sum_bool]
  simp [toll,node,row,Venue.guard,F.P.O.end_count]
  omega

lemma weight_sum (p : Equiv.Perm J) (g : ℕ)
    (he : 2*Fintype.card E = 3*Fintype.card J) :
    (∑ u, F.weight p g u) = 36*Fintype.card J +
      g*(4*F.P.O.heads.card + 2*(∑ i, changed p F.R i)) := by
  simp only [weight,sum_add_distrib,← mul_sum,toll_sum,sum_const,card_univ,
    smul_eq_mul,mul_one,Venue.card he]

lemma weight_bound (he : 2*Fintype.card E = 3*Fintype.card J)
    (hp : 1000000*F.P.O.heads.card ≤ 3*Fintype.card J)
    (hc : g*(∑ i, changed p F.R i) ≤ 4*Fintype.card J)
    (hg : 100000000 ≤ g) :
    500000*(∑ u, F.weight p g u) ≤ 7*Fintype.card J*g := by
  rw [F.weight_sum p g he]
  nlinarith only [hc,Nat.mul_le_mul_right g hp,Nat.mul_le_mul_left (Fintype.card J) hg,
    Nat.zero_le (Fintype.card J)]

variable {F s} {S : Finset (Venue J E)} {w : Cube E}
    {H : Type} [Group H] {A : Alphabet H g}

omit [Fintype J] in
lemma aligned (h : Visited F s w S) (ht : ∀ u ∈ S, F.toll p u = 0) : Aligned F p S where
  good b j hj := by
    have hh := ht _ hj
    simpa [toll,Venue.guard,changed] using hh
  wired b i x hx t := by
    have hh := ht _ (h.entire hx 0)
    have he : F.P.O.ends i = 0 := by simpa [toll,node] using hh
    by_contra! hn
    have hd := F.P.O.loose (i,t) hn
    change 1 ≤ F.P.O.ends i at hd
    omega

omit [Fintype J] in
theorem cover (L : F.P.Lift A) (hp : Ideal A L.coord p)
    {t : Cube J} (hs : F.P.Signals t s) (hw : F.P.RealizesInput t w) :
    (factor hs hw).CoverCharge g (F.weight p g) := by
  classical
  intro S hu hc
  have h := Visited.of_closed hc
  by_cases ht : ∀ u ∈ S, F.toll p u = 0
  · have he := h.large L hp (aligned h ht) hu
    have hh : S.card ≤ ∑ u ∈ S, F.weight p g u := by
      simpa [weight] using sum_le_sum (s := S) (fun u _ =>
        (Nat.le_add_right 1 (g*F.toll p u)))
    exact he.le.trans hh
  · push Not at ht
    obtain ⟨u,hu,hn⟩ := ht
    apply le_trans _ (single_le_sum (f := F.weight p g) (fun _ _ => Nat.zero_le _) hu)
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans (Nat.le_add_left _ _)

end Frame

end FixedHost.Rank.Graphic
