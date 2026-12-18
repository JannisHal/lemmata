module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.StretchWalk
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Lift a factor by using each whole path. A closed union of lifted
cycles contains either all or none of any one path. The old charge
sits only on the first vertex, with no change in total.
-/
variable {V : Type} {G H : SimpleGraph V}

def Factor.graph (F : Factor G) : SimpleGraph V where
  Adj i j := j ∈ F.nb i
  symm := ⟨fun _ _ h => F.symm h⟩
  loopless := ⟨fun _ h => (F.sub h).ne rfl⟩

lemma Factor.subgraph (F : Factor G) : F.graph ≤ G := fun _ _ h => F.sub h

def Factor.of_graph (h : H ≤ G) (d : ∀ i, DegreeAt H i 2) : Factor G where
  nb x := (d x).choose
  two x := (d x).choose_spec.1
  symm {x y} he := ((d y).choose_spec.2 x).mp (((d x).choose_spec.2 y).mpr he).symm
  sub {x y} he := h (((d x).choose_spec.2 y).mpr he)

lemma Factor.of_graph_mem (h : H ≤ G) (d : ∀ i, DegreeAt H i 2) {i j : V} :
    j ∈ (Factor.of_graph h d).nb i ↔ H.Adj i j := ((d i).choose_spec.2 j).symm

namespace Stretch
variable {P : Stretch V} {b : Bool}

lemma Fits.factor (f : P.Fits G) (F : Factor G) : P.Fits F.graph := by
  classical
  refine ⟨f.distinct,?_⟩
  intro i hi j
  have he : F.nb i = {P.l i,P.r i} := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_pair (f.distinct _ hi),F.two])
    intro a ha
    rw [mem_insert,mem_singleton]
    exact (f.neighbors _ hi _).mp (F.sub ha)
  change j ∈ F.nb i ↔ _
  rw [he,mem_insert,mem_singleton]

variable [DecidableEq V]

lemma all_two (f : P.Fits G) (F : Factor G) :
    ∀ x, DegreeAt (P.graph F.graph false) x 2 := by
  intro x
  by_cases hx : P.gap x.1 = 0
  · exact small hx ⟨F.nb _,F.two _,fun _ => Iff.rfl⟩
  · exact path_two (f.factor F) (Nat.pos_of_ne_zero hx)

def liftFactor (f : P.Fits G) (F : Factor G) (b : Bool) : Factor (P.graph G b) :=
  Factor.of_graph (fun _ _ h => P.monotone F.subgraph h) (all_two f F)

lemma lift_iff {f : P.Fits G} {F : Factor G} {x y : P.City} :
    y ∈ (liftFactor f F b).nb x ↔ (P.graph F.graph false).Adj x y :=
  Factor.of_graph_mem _ _

lemma whole {f : P.Fits G} {F : Factor G} {S : Finset P.City}
    (hc : (liftFactor f F b).Closed S) {x y : P.City} (hx : x ∈ S) (he : x.1 = y.1) :
    y ∈ S :=
  propagate (P.same_reach (G := F.graph) (b := false) he)
    (Q := fun z => z ∈ S) (fun i j h hi => hc i hi j (lift_iff.mpr h)) hx

lemma image_closed {f : P.Fits G} {F : Factor G} {S : Finset P.City}
    (hc : (liftFactor f F b).Closed S) :
    F.Closed (S.image Sigma.fst) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have hp : P.port x.1 j ∈ S := whole hc hx rfl
  have ha : F.graph.Adj x.1 j := hj
  exact mem_image.mpr ⟨_,hc _ hp _ (lift_iff.mpr (P.exterior ha)),rfl⟩

variable (P)

def charge (q : V → ℕ) (x : P.City) : ℕ := if x.2.val = 0 then q x.1 else 0

omit [DecidableEq V] in
lemma charge_sum [Fintype V] (q : V → ℕ) :
    (∑ x, P.charge q x) = ∑ i, q i := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp [charge]

variable {P}

theorem lift_charge {g : ℕ} {q : V → ℕ} (f : P.Fits G) (F : Factor G)
    (h : F.CoverCharge g q) : (liftFactor f F b).CoverCharge g (P.charge q) := by
  intro S hs hc
  have hi : Function.Injective P.start := fun _ _ e => congrArg Sigma.fst e
  have hu : (S.image Sigma.fst).image P.start ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact whole hc hy rfl
  have hl := sum_le_sum_of_subset (f := P.charge q) hu
  rw [sum_image hi.injOn] at hl
  exact (h _ (hs.image _) (image_closed hc)).trans hl

end Stretch

end FixedHost.Rank.Graphic
