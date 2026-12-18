module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Stretch
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
External edges of a stretched graph use specified ports. This gives
the two facts needed before contraction, and support after contraction.
-/
namespace Stretch
variable {V : Type} [DecidableEq V] [Fintype V] {P : Stretch V}
    {G : SimpleGraph V} {b : Bool} {D : SubtourFree P.City}

lemma crossing (h : Supported (P.graph G b) D) {i j : V} (hne : i ≠ j) :
    P.cells.cross D i j = D.w (P.port i j) (P.port j i) := by
  have ha (x y : P.City) (hx : x ∈ P.cells.cell i) (hy : y ∈ P.cells.cell j)
      (hw : 0 < D.w x y) : x = P.port i j ∧ y = P.port j i := by
    obtain rfl := (P.mem_cell i x).mp hx
    obtain rfl := (P.mem_cell j y).mp hy
    exact (P.across (h hw) hne).2
  have hp : P.port i j ∈ P.cells.cell i := by simp
  have hq : P.port j i ∈ P.cells.cell j := by simp
  unfold Clusters.cross
  rw [sum_eq_single_of_mem _ hp]
  · rw [sum_eq_single_of_mem _ hq]
    intro y hy hn
    exact Nat.eq_zero_of_not_pos fun hw => hn (ha _ _ hp hy hw).2
  · intro x hx hn
    exact sum_eq_zero fun y hy => Nat.eq_zero_of_not_pos fun hw => hn (ha x y hx hy hw).1

lemma adjacent (h : Supported (P.graph G b) D) {i j : V} (hne : i ≠ j)
    (hh : 0 < P.cells.cross D i j) : G.Adj i j := by
  rw [crossing h hne] at hh
  exact (P.across (h hh) hne).1

def ports (f : P.Fits G) (h : Supported (P.graph G b) D) : P.cells.Ports D where
  l := P.l
  r := P.r
  single i j hn := by rw [crossing h hn]; exact D.binary _ _
  contacts i hi j hn hx :=
    (f.neighbors i (by rw [card_cell] at hi; omega) j).mp (adjacent h hn hx)

theorem project [Nontrivial V] (f : P.Fits G) (h : Supported (P.graph G b) D) :
    ∃ B : SubtourFree V, Supported G B ∧ (∑ i, B.loss i) ≤ ∑ x, D.loss x := by
  let H := ports f h
  refine ⟨H.projection,?_,H.conservation⟩
  intro i j hh
  exact adjacent h (H.inherited hh).1 (H.inherited hh).2

theorem no [Nontrivial V] {m : ℕ} (f : P.Fits G)
    (h : ∀ B : SubtourFree V, Supported G B → 4238*m ≤ 10000*∑ i, B.loss i)
    (C : Circuit P.City) :
    20000*Fintype.card P.City + 4238*m ≤ 10000*C.twiceCost (near (P.graph G b)) := by
  obtain ⟨B,hB,hc⟩ := project f (retained (P.graph G b) C)
  have := h B hB
  rw [Circuit.payment]
  omega

end Stretch

end FixedHost.Rank.Graphic
