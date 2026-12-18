module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Sites
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Pair the two occurrences of every switch. Opposite endpoints have
opposite layer parity. If two switches have the same endpoints,
the two-letter walk forces their colors to agree. Each row has only
one occurrence of a given color.
-/

namespace Layered
variable {H : Type} [Group H] {l n g : ℕ} (A : Alphabet H g) (ω : Draws H l n)

def startAt (i : Tile H l n) : Side (Tile H l n) := (i,offset i.1.1)

def first (i : Tile H l n) : Half H l n := (split.symm (site A ω (startAt i))).2
def last (i : Tile H l n) : Half H l n := (split.symm (site A ω (other (startAt i)))).2

lemma first_site (i : Tile H l n) :
    split (false,first A ω i) = site A ω (startAt i) := by
  apply split.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Prod.ext (slot_even _ _).symm rfl

lemma last_site (i : Tile H l n) :
    split (true,last A ω i) = site A ω (other (startAt i)) := by
  apply split.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Prod.ext (slot_odd _ _).symm rfl

lemma simple (hg : 2 ≤ g) (i j : Tile H l n)
    (hi : first A ω i = first A ω j) (hj : last A ω i = last A ω j) : i = j := by
  have hf : site A ω (startAt i) = site A ω (startAt j) := by
    rw [← first_site,hi,first_site]
  have hl : site A ω (other (startAt i)) = site A ω (other (startAt j)) := by
    rw [← last_site,hj,last_site]
  have he := turn A ω (startAt i)
  rw [hf,hl] at he
  have hc : i.1.1 = j.1.1 := by
    by_contra hn
    exact A.unequal hg he (turn A ω (startAt j)) (fun h => hn (congrArg (fun z : Letter => z.1) h))
  have hs : startAt i = startAt j := (faces A ω).injective (Prod.ext hf hc)
  exact congrArg Prod.fst hs

variable [DecidableEq H]

def ports (j : Row H l n) := univ.image (fun c => (port A ω j c).1)

lemma ports_eq (j : Row H l n) (i : Tile H l n) : i ∈ ports A ω j ↔
    j = split (false,first A ω i) ∨ j = split (true,last A ω i) := by
  rw [first_site,last_site,ports,mem_image]
  constructor
  · rintro ⟨c,_,rfl⟩
    let a := port A ω j c
    have hh : a = startAt a.1 ∨ a = other (startAt a.1) := by
      unfold startAt other
      simp only [Prod.ext_iff,true_and]
      cases offset a.1.1.1 <;> cases a.2 <;> decide
    change j = site A ω (startAt a.1) ∨ j = site A ω (other (startAt a.1))
    have hj : j = site A ω a := (site_port A ω _ _).symm
    rw [hj]
    exact hh.imp (congrArg _) (congrArg _)
  · rintro (rfl|rfl)
    · exact ⟨_,mem_univ _,congrArg Prod.fst (port_site A ω (startAt i))⟩
    · exact ⟨_,mem_univ _,congrArg Prod.fst (port_site A ω (other (startAt i)))⟩

def graph (hg : 2 ≤ g) : Cubic (Row H l n) (Tile H l n) (Half H l n) where
  row := ports A ω
  triple j := by
    have hi : Function.Injective (fun c => (port A ω j c).1) := by
      intro c d h
      exact congrArg (fun i : Tile H l n => i.1.1) h
    rw [ports,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  split := split
  left := first A ω
  right := last A ω
  simple := simple A ω hg
  incidence i j := ports_eq A ω j i

def plan (hg : 2 ≤ g) : Plan (Row H l n) (Tile H l n) (Half H l n) where
  G := graph A ω hg
  O := order H l n
  color i := i.1.1
  face := faces A ω
  second _ := rfl
  rows _ := rfl

def lift (hg : 2 ≤ g) : (plan A ω hg).Lift A where
  coord j := j.1.2
  turn := turn A ω
  wire := cable A ω

end Layered

end FixedHost.Rank.Paired
