module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Journey
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Trails in a matching of switch sides. All interior sides are paired
internally. A maximum trail can therefore be removed as one component.
-/

abbrev Side (E : Type) := E × Bool

def other {E : Type} (a : Side E) : Side E := (a.1,!a.2)

@[simp] lemma other_other {E : Type} (a : Side E) : other (other a) = a := by
  simp [other]

structure Matching (E : Type) where
  join : Side E → Side E → Prop
  symm : ∀ {a b}, join a b → join b a
  irr : ∀ a, ¬join a a
  unique : ∀ {a b c}, join a b → join a c → b = c

namespace Matching
variable {E : Type} [DecidableEq E]

inductive Trail (M : Matching E) : Side E → Side E → Finset E → Prop
  | tile (a : Side E) : Trail M a (other a) {a.1}
  | glue {a b c d : Side E} {S T : Finset E} :
      Trail M a b S → Trail M c d T → M.join b c → Disjoint S T → Trail M a d (S ∪ T)

variable {M : Matching E} {a b c d : Side E} {S T : Finset E}

lemma Trail.reverse (t : M.Trail a b S) : M.Trail b a S := by
  induction t with
  | tile x =>
    have h := Trail.tile (M := M) (other x)
    rw [other_other] at h
    exact h
  | glue _ _ h hd il ir =>
    rw [union_comm]
    exact .glue ir il (M.symm h) hd.symm

lemma Trail.ends (t : M.Trail a b S) : a.1 ∈ S ∧ b.1 ∈ S ∧ a ≠ b := by
  induction t with
  | tile x =>
    obtain ⟨i,u⟩ := x
    cases u <;> simp [other]
  | glue _ _ _ hd il ir =>
    exact ⟨mem_union_left _ il.1,mem_union_right _ ir.2.1,fun he =>
      disjoint_left.mp hd (by rw [he] at il; exact il.1) ir.2.1⟩

lemma Trail.inside (t : M.Trail a b S) {i j : Side E} (hi : i.1 ∈ S)
    (hia : i ≠ a) (hib : i ≠ b) (h : M.join i j) :
    j.1 ∈ S ∧ j ≠ a ∧ j ≠ b := by
  induction t with
  | tile x =>
    obtain ⟨e,u⟩ := x
    obtain ⟨f,v⟩ := i
    have he : f = e := mem_singleton.mp hi
    subst f
    cases u <;> cases v <;> simp_all [other]
  | @glue a b c d S T y z hl hd is it =>
    have hdiff : ∀ x : Side E, x.1 ∈ S → ∀ y : Side E, y.1 ∈ T → x ≠ y := by
      intro x hx y hy he
      subst y
      exact disjoint_left.mp hd hx hy
    rcases mem_union.mp hi with hi|hi
    · by_cases hb : i = b
      · subst i
        have hj := M.unique h hl
        subst j
        exact ⟨mem_union_right _ z.ends.1,(hdiff _ y.ends.1 _ z.ends.1).symm,z.ends.2.2⟩
      · have hh := is hi hia hb
        exact ⟨mem_union_left _ hh.1,hh.2.1,hdiff _ hh.1 _ z.ends.2.1⟩
    · by_cases hc : i = c
      · subst i
        have hj := M.unique h (M.symm hl)
        subst j
        exact ⟨mem_union_left _ y.ends.2.1,y.ends.2.2.symm,hdiff _ y.ends.2.1 _ z.ends.2.1⟩
      · have hh := it hi hc hib
        exact ⟨mem_union_right _ hh.1,(hdiff _ y.ends.1 _ hh.1).symm,hh.2.2⟩

end Matching

namespace Matching
variable {E : Type} [DecidableEq E] (M : Matching E)

def Closed (U : Finset E) : Prop :=
  ∀ ⦃i j⦄, i.1 ∈ U → M.join i j → j.1 ∈ U

def Largest (U S : Finset E) : Prop :=
  S ⊆ U ∧ ∀ ⦃a b T⦄, M.Trail a b T → T ⊆ U → T.card ≤ S.card

theorem maximal {U : Finset E} (hn : U.Nonempty) :
    ∃ (S : Finset E) (a b : Side E), M.Trail a b S ∧ M.Largest U S := by
  classical
  let D := U.powerset.filter (fun S => ∃ a b, M.Trail a b S)
  obtain ⟨i,hi⟩ := hn
  have hd : D.Nonempty := ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
    ⟨_,_,Trail.tile (i,false)⟩⟩⟩
  obtain ⟨S,hS,he⟩ := exists_max_image D Finset.card hd
  obtain ⟨hU,a,b,t⟩ := mem_filter.mp hS
  refine ⟨S,a,b,t,mem_powerset.mp hU,?_⟩
  intro c d T ht hT
  exact he T (mem_filter.mpr ⟨mem_powerset.mpr hT,⟨c,d,ht⟩⟩)

variable {M} {U S : Finset E} {a b : Side E}

lemma Largest.no_exit (h : M.Largest U S) (hu : M.Closed U) (t : M.Trail a b S)
    {c : Side E} (hl : M.join b c) : c.1 ∈ S := by
  by_contra hn
  have hd : Disjoint S {c.1} := disjoint_singleton_right.mpr hn
  have hc : c.1 ∈ U := hu (h.1 t.ends.2.1) hl
  have hs := h.2 (t.glue (.tile c) hl hd)
    (union_subset h.1 (singleton_subset_iff.mpr hc))
  rw [card_union_of_disjoint hd,card_singleton] at hs
  omega

lemma Largest.closed (h : M.Largest U S) (hu : M.Closed U) (t : M.Trail a b S) :
    M.Closed S := by
  intro i j hi hj
  by_cases ha : i = a
  · subst i; exact h.no_exit hu t.reverse hj
  by_cases hb : i = b
  · subst i; exact h.no_exit hu t hj
  exact (t.inside hi ha hb hj).1

lemma Closed.remove (hu : M.Closed U) (hs : M.Closed S) : M.Closed (U \ S) := by
  intro i j hi hj
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hu hi hj,fun h => hi' (hs h (M.symm hj))⟩

lemma closes (hs : M.Closed S) (t : M.Trail a b S)
    {i : Side E} (hi : M.join b i) : M.join b a := by
  by_cases ha : i = a
  · subst i; exact hi
  have hb : i ≠ b := fun he => M.irr b (he ▸ hi)
  have he := t.inside (hs t.ends.2.1 hi) ha hb (M.symm hi)
  exact (he.2.2 rfl).elim

end Matching

end FixedHost.Rank.Paired
