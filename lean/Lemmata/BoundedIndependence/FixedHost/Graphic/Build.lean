module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Charge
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

/-!
Both directions of the graph reduction. The no tests use all
retained edge sets. For each yes input the factor weight gives
an upper bound for one tour, independently of the no inputs.
-/
variable [DecidableEq J] [Fintype J] [Fintype E] [Nonempty E]
    {V H : Type} [Group H] {g : ℕ} {A : Alphabet H g} {p : Equiv.Perm J} {k n : ℕ}
    (D : Fill J)

theorem build (L : F.P.Lift A) (hi : Ideal A L.coord p) (hr : Single F.R)
    (hc : g*(∑ i, changed p F.R i) ≤ 4*Fintype.card J)
    (hg : 100000000 ≤ g) (hs : 1000000*F.P.O.heads.card ≤ 3*Fintype.card J)
    (hm : Fintype.card J = 10000*n) (he : 2*Fintype.card E = 3*Fintype.card J)
    (hz : D.regular = true → D.extra % 2 = 0) (hd : 1000*D.extra ≤ Fintype.card J)
    {σ : Cube J → Side E → Bool}
    (hσ : ∀ z, F.P.Signals z (σ z))
    (hl : ∀ a, ∃ U : Finset J, U.card ≤ k ∧ Local.Reads U (fun x => σ x a))
    {S : J → Finset V} (hy : ∀ y, ∃ w, F.P.RealizesInput (evaluate S y) w)
    {a : Cube J} (hn : ∀ w, 2119*n < F.P.G.score F.P.O a w) :
    Core (fun z => F.net (σ z)) (translate S a) (evaluate S)
      (F.stretch D) k (Fintype.card J) D.regular := by
  have hh : 0 < Fintype.card J := by have := Fintype.card_pos (α := E); omega
  have hv : Nonempty (Venue J E) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty E)
    exact ⟨node true i 0⟩
  refine ⟨?_,fun z => F.fits _ D,fun h => F.lengths D h (hz h),
    fun h z => F.unchanged _ D h,⟨scope hσ hl⟩,
    fun z => (F.robust (σ z) hr).connected,fun z => F.cap _,
    fun x y => F.alternative _ D _,?_,?_⟩
  · rw [F.size D he]
    refine ⟨hh,Nat.le_add_right _ _,?_⟩
    rw [add_mul,one_mul,mul_add,mul_assoc]
    omega
  · intro x B hb
    obtain ⟨u,hu⟩ := hy x
    exact sound (hσ _) hu hn hm hb
  · intro y
    obtain ⟨w,hw⟩ := hy y
    exact ⟨factor (hσ _) hw,g,F.weight p g,by omega,cover L hi _ hw,
      F.weight_bound he hs hc hg⟩

def graphs (σ : Cube J → Side E → Bool) : Cube J → SimpleGraph (F.stretch D).City :=
  fun z => (F.stretch D).graph (F.net (σ z)) D.regular

theorem robust_graphs (σ : Cube J → Side E → Bool) (hr : Single F.R) (z : Cube J) :
    Robust (F.graphs D σ z) :=
  Stretch.robust (F.fits _ D) (F.robust (σ z) hr)

end Frame

end FixedHost.Rank.Graphic
