module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.GuardCost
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
variable [Fintype J] [Fintype E] (D : SubtourFree (Venue J E)) (b : Bool)

/-!
Decode the two copies separately. Every unsatisfied row can be
charged to one of its terminals, its internal losses, or a guard
edge. A change on a wire uses only its two private terminals.
-/
variable {F s D} {t : Cube J} (h : Supported (F.net s) D) (hs : F.P.Signals t s)
include h hs

lemma row_error (w : Cube E) (j : J) (hj : t j ≠ parity (F.P.G.row j) w) :
    1 ≤ (∑ c, F.rowLoss s D b w (F.P.atRow j c)) + F.polygonCost D b j := by
  by_contra! hh
  have hz : (∑ c, F.rowLoss s D b w (F.P.atRow j c)) = 0 := by omega
  have ht (c : Color) : F.edgeBit s D b (F.P.atRow j c) (!s (F.P.atRow j c)) =
      (w (F.P.atRow j c).1 ^^ s (F.P.atRow j c)) := by
    have hu := sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp hz c (mem_univ c)
    simpa [rowLoss,dissent,mismatch] using hu
  have he := row_even b h (j := j) (by omega)
  simp_rw [ht] at he
  rw [sum_xor,hs.1,← F.P.parity_eq] at he
  cases hx : t j <;> cases hy : parity (F.P.G.row j) w <;> simp [hx,hy] at he hj

lemma flags_le (w : Cube E) :
    (F.P.G.flags t w).card ≤ (∑ a, F.rowLoss s D b w a) + ∑ j, F.polygonCost D b j := by
  let f := F.rowLoss s D b w
  calc
    (F.P.G.flags t w).card = ∑ _ ∈ F.P.G.flags t w, (1:ℕ) := by simp
    _ ≤ ∑ j ∈ F.P.G.flags t w, ((∑ c, f (F.P.atRow j c)) + F.polygonCost D b j) :=
      sum_le_sum (fun j hj => row_error b h hs w j ((F.P.G.mem_flags t w j).mp hj))
    _ ≤ ∑ j, ((∑ c, f (F.P.atRow j c)) + F.polygonCost D b j) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [sum_add_distrib,← F.P.face.symm.sum_comp (F.rowLoss s D b w),Fintype.sum_prod_type]

theorem decode :
    ∃ w, F.P.G.score F.P.O t w ≤
      (∑ i, ∑ x, D.loss (node b i x)) +
        ((∑ j, ∑ y, D.loss (row b j y)) + ∑ j, D.loss (guard b j)) := by
  obtain ⟨w,hw⟩ := read_all b h
  have hf := flags_le b h hs w
  rw [sum_polygonCost b h] at hf
  have hm := F.marks_le D b hs w
  refine ⟨w,?_⟩
  unfold Paired.Cubic.score
  omega

theorem two_scores (r : ℕ) (hr : ∀ w, r < F.P.G.score F.P.O t w) :
    2*r ≤ ∑ u, D.loss u := by
  rw [Venue.sums,Fintype.sum_bool]
  obtain ⟨w,hw⟩ := decode true h hs
  obtain ⟨v,hv⟩ := decode false h hs
  have := hr w
  have := hr v
  omega

omit h hs in
theorem sound {V : Type} {S : J → Finset V} {n : ℕ} {a : Cube J} {y : Cube V}
    {u : Cube E} (hs : F.P.Signals (translate S a y) s)
    (hu : F.P.RealizesInput (evaluate S y) u) (hn : ∀ w, 2119*n < F.P.G.score F.P.O a w)
    (hm : Fintype.card J = 10000*n) (h : Supported (F.net s) D) :
    4238*Fintype.card J ≤ 10000*∑ i, D.loss i := by
  have hh (w : Cube E) : 2119*n < F.P.G.score F.P.O (translate S a y) w := by
    unfold translate
    rw [F.P.shifted hu]
    exact hn _
  have := two_scores h hs _ hh
  omega

end Frame

end FixedHost.Rank.Graphic
