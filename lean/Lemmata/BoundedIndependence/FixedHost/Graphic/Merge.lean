module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Pay
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Choose a permutation with as few closed sets as possible among
the admissible states. Connectivity then forces a single orbit.
-/
variable {V : Type} {p : Equiv.Perm V} {G : SimpleGraph V} {S T : Finset V} {u v : V}
    {g : ℕ} {q : V → ℕ}

lemma crossing (hc : G.Connected) (hin : S.Nonempty) (hout : ∃ v, v ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, G.Adj i j := by
  by_contra! h
  obtain ⟨i,hi⟩ := hin
  obtain ⟨j,hj⟩ := hout
  obtain ⟨w⟩ := hc i j
  apply hj
  clear hj
  induction w with
  | nil => exact hi
  | @cons a b c e w ih =>
    apply ih
    exact by_contra fun hn => h a hi b hn e

variable [Fintype V]

def Single (p : Equiv.Perm V) : Prop :=
  ∀ S : Finset V, S.Nonempty → Stable p S → S = univ

def sets (p : Equiv.Perm V) : Finset (Finset V) := by
  classical
  exact univ.filter (Stable p)

@[simp] lemma mem_sets : S ∈ sets p ↔ Stable p S := by simp [sets]

lemma decrease [DecidableEq V] (ht : Stable p T) (hu : u ∈ T) (hv : v ∉ T) :
    (sets (merge p u v)).card < (sets p).card := by
  refine card_lt_card ⟨fun S h => mem_sets.mpr (merge_stable ht hu hv (mem_sets.mp h)).1,?_⟩
  intro hh
  have he := (merge_stable ht hu hv (mem_sets.mp (hh (mem_sets.mpr ht)))).2
  exact hv (he.mp hu)

structure State (G : SimpleGraph V) (g : ℕ) (q : V → ℕ) (p : Equiv.Perm V) : Prop where
  ready : Ready G p
  paid : Paid G g q p
  short : ∀ i, G.dist i (p i) ≤ 2

theorem State.finish (h : State G g q p) (hc : G.Connected) :
    ∃ p : Equiv.Perm V, Single p ∧ Paid G g q p ∧ ∀ x, G.dist x (p x) ≤ 2 := by
  classical
  let T := univ.filter (State G g q)
  have he : T.Nonempty := ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image T (fun r => (sets r).card) he
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hr).2
  refine ⟨r,?_,h₂,h₃⟩
  intro S hs ht
  by_contra hn
  have hh : ∃ v, v ∉ S := by
    by_contra! h'
    exact hn (eq_univ_of_forall h')
  obtain ⟨u,hu,v,hv,had⟩ := crossing hc hs hh
  have hx : merge r u v ∈ T :=
    mem_filter.mpr ⟨mem_univ _,h₁.swap ht hu hv had,h₂.swap ht hu hv,h₁.two ht hu hv had hc h₃⟩
  exact (decrease ht hu hv).not_ge (hmin _ hx)

theorem one_cycle (hc : G.Connected) (hg : AtMostThree G)
    (hp : ∀ i, G.Adj i (p i)) (hne : ∀ i, p i ≠ p.symm i) (hq : Funded g q p) :
    ∃ r : Equiv.Perm V, Single r ∧ Paid G g q r ∧ ∀ i, G.dist i (r i) ≤ 2 := by
  have hs : State G g q p :=
    ⟨initial hg hp hne,hq.paid hp,fun i => (SimpleGraph.dist_eq_one_iff_adj.mpr (hp i)).le.trans
      (by decide)⟩
  exact hs.finish hc

end FixedHost.Rank.Graphic
