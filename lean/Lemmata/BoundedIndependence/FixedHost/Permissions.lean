module

public import Lemmata.BoundedIndependence.FixedHost.Guards
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Local formulas for allowed pairs. Unused links at free vertices can
    be removed. The canonical price here keeps all free-to-free pairs. -/
namespace FixedHost.Blueprint
open Finset City
noncomputable section
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J] [Nonempty J]
    (A : Ordered V J) (p : ℕ) (b : J → Bool)

abbrev price : Pricing (cities A p) := (strips A p).pricing b
abbrev allow := (strips A p).permits b

lemma price_zero {x y : cities A p} (h : allow A p b x y) (k : allow A p b y x) :
    (price A p b).extra x y = 0 := by
  classical
  simp [price,Pricing.extra,Strips.pricing,show (strips A p).permits b x y from h,
    show (strips A p).permits b y x from k]

lemma price_one {x y : cities A p} (h : ¬ allow A p b x y) :
    (price A p b).extra x y = 1 := by
  classical
  simp [price,Pricing.extra,Strips.pricing,show ¬ (strips A p).permits b x y from h]

lemma reverse (x y : cities A p) :
    (price A p b).extra x y = (price A p b).extra y x := by
  simp only [Pricing.extra,(price A p b).symm x y]

lemma at_gate (v : Option V) (x : cities A p) : allow A p b (gate v) x := by
  change (∀ j, (shape A p j).permits (b j) _ _) ∧ (gate v ∈ guards A p → _)
  simp [guard_iff,RowShape.permits,shape,tile,Tile.permits,point]

lemma at_pad (i : Fin p) (x : cities A p) : allow A p b (pad i) x := by
  change (∀ j, (shape A p j).permits (b j) _ _) ∧ (pad i ∈ guards A p → _)
  simp [guard_iff,RowShape.permits,shape,tile,Tile.permits,point]

lemma at_guard (k : Option J) (x : cities A p)
    (h : x = back A p ((circle J).next.symm k) ∨ x = front A p k) :
    allow A p b (City.guard k) x := by
  change (∀ j, (shape A p j).permits (b j) _ _) ∧
    (City.guard k ∈ guards A p → x ∈ neighbors A p (City.guard k))
  simp [RowShape.permits,shape,tile,Tile.permits,point,neighbors,h]

lemma at_u (j : J) (y : cities A p) :
    allow A p b (u j) y ↔
      (y = City.guard (some j) ∨ y = out j ∨ y ∈ contacts A p j 2 ∨ y ∈ contacts A p j 5) ∧
      (b j = false → y ∉ contacts A p j 5) ∧
      (b j = true → y ∉ contacts A p j 2 ∧ y ≠ out j) := by
  change ((∀ i, (shape A p i).permits (b i) (u j) y) ∧ (u j ∈ guards A p → _)) ↔ _
  simp [guard_iff,RowShape.permits,shape,tile,Tile.permits,point,forall_and]

lemma at_out (j : J) (y : cities A p)
    (h : y = City.guard ((circle J).next (some j)) ∨ y = u j ∨ y ∈ contacts A p j 2) :
    allow A p b (out j) y := by
  change (∀ i, (shape A p i).permits (b i) (out j) y) ∧ (out j ∈ guards A p → _)
  simpa [guard_iff,RowShape.permits,shape,tile,Tile.permits,point] using h

omit [Nonempty J] in
lemma equal_tile {i j : J} {a v : V} {k l : Fin 8}
    (h : point A p j v k = (tile A p i a).pt l) :
    tile A p j v = tile A p i a := by
  change point A p j v k = point A p i a l at h
  have he := (site.inj h).1
  subst i
  have hv : index A j v = index A j a := eq_of_heq (site.inj h).2.1
  simp only [tile,point,hv]

lemma at_site (j : J) (v : V) (k : Fin 8) (y : cities A p)
    (h : (tile A p j v).permits (point A p j v k) y) :
    allow A p b (point A p j v k) y := by
  change (∀ i, (shape A p i).permits (b i) _ _) ∧ (point A p j v k ∈ guards A p → _)
  refine ⟨?_,by simp [point,guard_iff]⟩
  intro i
  refine ⟨?_,by simp [point,shape]⟩
  intro a
  change (tile A p i a).permits _ _
  by_cases hm : ∃ l, point A p j v k = (tile A p i a).pt l
  · obtain ⟨l,hl⟩ := hm
    rw [← equal_tile A p hl]
    exact h
  push Not at hm
  simp [Tile.permits,hm]

end
end FixedHost.Blueprint
