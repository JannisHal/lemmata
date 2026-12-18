module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Project
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
On a nontrivial path each vertex has a predecessor and a
successor. At the ends these are old neighbors, at their own
ports. The optional antipodal edge will be counted separately.
-/
namespace Stretch
variable {V : Type} [DecidableEq V] (P : Stretch V) {G : SimpleGraph V}

def Prev (x y : P.City) : Prop :=
  (x.1 = y.1 ∧ y.2.val + 1 = x.2.val) ∨
    (x.2.val = 0 ∧ y = P.port (P.l x.1) x.1)

def Next (x y : P.City) : Prop :=
  (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
    (x.2.val = P.gap x.1 ∧ y = P.port (P.r x.1) x.1)

lemma prev (x : P.City) : ∃! y, P.Prev x y := by
  by_cases h : x.2.val = 0
  · refine ⟨_,.inr ⟨h,rfl⟩,?_⟩
    rintro y (⟨_,hy⟩|⟨_,hy⟩)
    · omega
    · exact hy
  · let z : P.City := ⟨x.1,⟨x.2.val-1,by have := x.2.isLt; omega⟩⟩
    have hz : z.2.val = x.2.val-1 := rfl
    refine ⟨z,.inl ⟨rfl,by omega⟩,?_⟩
    rintro y (⟨he,hy⟩|⟨he,_⟩)
    · exact P.ext he.symm (by omega)
    · exact (h he).elim

lemma next (x : P.City) : ∃! y, P.Next x y := by
  have hx := x.2.isLt
  by_cases h : x.2.val = P.gap x.1
  · refine ⟨_,.inr ⟨h,rfl⟩,?_⟩
    rintro y (⟨he,hy⟩|⟨_,hy⟩)
    · have := congrArg P.gap he
      have := y.2.isLt
      omega
    · exact hy
  · let z : P.City := ⟨x.1,⟨x.2.val+1,by omega⟩⟩
    have hz : z.2.val = x.2.val+1 := rfl
    refine ⟨z,.inl ⟨rfl,hz.symm⟩,?_⟩
    rintro y (⟨he,hy⟩|⟨he,_⟩)
    · exact P.ext he.symm (by omega)
    · exact (h he).elim

variable {P} {x y : P.City} (f : P.Fits G) (hx : 0 < P.gap x.1)
include f hx

lemma disjoint_sides (ha : P.Prev x y) (hb : P.Next x y) : False := by
  rcases ha with ⟨he,ha⟩|⟨he,ha⟩ <;> rcases hb with ⟨hh,hb⟩|⟨hh,hb⟩
  · omega
  · have hr := (f.neighbors _ hx _).mpr (Or.inr rfl)
    exact hr.ne (he.trans (congrArg Sigma.fst hb))
  · have hl := (f.neighbors _ hx _).mpr (Or.inl rfl)
    exact hl.ne (hh.trans (congrArg Sigma.fst ha))
  · omega

lemma path_iff : (P.graph G false).Adj x y ↔ P.Prev x y ∨ P.Next x y := by
  constructor
  · rintro (⟨ha,hx',hy⟩|⟨he,h|h⟩|⟨h,_⟩)
    · rcases (f.neighbors _ hx _).mp ha with he | he
      · rw [he,P.port_eq,ite_eq_right (f.distinct _ hx)] at hx'
        exact .inl (.inr ⟨congrArg (fun z : P.City => z.2.val) hx',by rw [he] at hy; exact hy⟩)
      · rw [he,P.port_eq,ite_eq_left rfl] at hx'
        exact .inr (.inr ⟨congrArg (fun z : P.City => z.2.val) hx',by rw [he] at hy; exact hy⟩)
    · exact .inr (.inl ⟨he,h⟩)
    · exact .inl (.inl ⟨he,h⟩)
    · cases h
  · rintro ((⟨he,h⟩|⟨h,rfl⟩)|(⟨he,h⟩|⟨h,rfl⟩))
    · exact P.inside ⟨he,Or.inr h⟩
    · have ha : G.Adj x.1 (P.l x.1) := (f.neighbors _ hx _).mpr (Or.inl rfl)
      have hh : x = P.port x.1 (P.l x.1) := by
        rw [P.port_eq,ite_eq_right (f.distinct _ hx)]
        exact P.ext rfl h
      exact .inl ⟨ha,hh,rfl⟩
    · exact P.inside ⟨he,Or.inl h⟩
    · have ha : G.Adj x.1 (P.r x.1) := (f.neighbors _ hx _).mpr (Or.inr rfl)
      have hh : x = P.port x.1 (P.r x.1) := by
        rw [P.port_eq,ite_eq_left rfl]
        exact P.ext rfl h
      exact .inl ⟨ha,hh,rfl⟩

lemma path_two :
    ∃ U : Finset P.City, U.card = 2 ∧ ∀ y, (P.graph G false).Adj x y ↔ y ∈ U := by
  obtain ⟨a,ha,ua⟩ := P.prev x
  obtain ⟨b,hb,ub⟩ := P.next x
  have hn : a ≠ b := fun he => disjoint_sides f hx ha (he.symm ▸ hb)
  refine ⟨{a,b},by simp [hn],?_⟩
  intro y
  rw [path_iff f hx,mem_insert,mem_singleton]
  exact or_congr ⟨ua _,fun he => he.symm ▸ ha⟩ ⟨ub _,fun he => he.symm ▸ hb⟩

end Stretch

end FixedHost.Rank.Graphic
