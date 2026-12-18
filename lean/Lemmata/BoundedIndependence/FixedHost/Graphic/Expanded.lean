module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Detour
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
It suffices to check a smaller graph, giving terminals and
a uniform way to lengthen degree-two vertices. In particular
the no-instance test quantifies over retained edge sets on
the smaller graph.
-/
variable {I V X Y : Type} [DecidableEq V] [Fintype V] {k m : ℕ} {regular : Bool}
    {G : Cube I → SimpleGraph V} {φ : X → Cube I} {ψ : Y → Cube I}
    {P : Stretch V}

def Scope.weaken {I V : Type} {G : Cube I → SimpleGraph V} {d e k : ℕ}
    (S : Scope G d k) (h : d ≤ e) : Scope G e k :=
  { S with degree := fun i => (S.degree i).trans h }

def AtMostFour {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x : V, ∃ U : Finset V, U.card ≤ 4 ∧ ∀ y, G.Adj x y → y ∈ U

def host {I V : Type} (G : Cube I → SimpleGraph V) : SimpleGraph V where
  Adj x y := ∃ z, (G z).Adj x y
  symm := ⟨fun _ _ ⟨z,h⟩ => ⟨z,h.symm⟩⟩
  loopless := ⟨fun _ ⟨_,h⟩ => h.ne rfl⟩

lemma Scope.four {I V : Type} {G : Cube I → SimpleGraph V} {k : ℕ}
    (S : Scope G 4 k) : AtMostFour (host G) := by
  intro i
  exact ⟨S.near i,S.degree i,fun _ ⟨_,h⟩ => S.covers h⟩

structure Core (G : Cube I → SimpleGraph V) (φ : X → Cube I) (ψ : Y → Cube I)
    (P : Stretch V) (k m : ℕ) (regular : Bool) : Prop where
  size : Size (Fintype.card P.City) m regular
  fits : ∀ z, P.Fits (G z)
  lengths : regular = true → P.EvenLengths
  unchanged : regular = true → ∀ z i, P.gap i = 0 → DegreeAt (G z) i 3
  scope : Nonempty (Scope G 4 k)
  connected : ∀ z, (G z).Connected
  degree : ∀ z, AtMostThree (G z)
  alternative : ∀ x y, P.Alternative (G x) (G y)
  no : ∀ x, ∀ B : SubtourFree V, Supported (G (φ x)) B → 4238*m ≤ 10000*∑ i, B.loss i
  yes : ∀ y, ∃ (F : Factor (G (ψ y))) (g : ℕ) (q : V → ℕ),
    0 < g ∧ F.CoverCharge g q ∧ 500000*(∑ i, q i) ≤ 7*m*g

namespace Core
variable (h : Core G φ ψ P k m regular)
include h

theorem certificate [Nontrivial V] :
    Certificate (fun z => P.graph (G z) regular) φ ψ k m regular := by
  refine ⟨h.size,⟨(Stretch.scope h.fits h.lengths h.scope.some).weaken (by decide)⟩,
    fun z => P.connected (h.connected z),
    fun z => Stretch.subcubic (h.fits z) (h.degree z) h.lengths,
    fun x y _ _ ha => Stretch.detour (h.alternative x y) (h.connected y) ha,
    fun x => Stretch.no (h.fits _) (h.no x),?_⟩
  intro y
  obtain ⟨F,g,q,hg,hc,hq⟩ := h.yes y
  exact ⟨Stretch.liftFactor (h.fits _) F regular,g,P.charge q,hg,
    Stretch.lift_charge _ F hc,by rw [P.charge_sum]; exact hq⟩

theorem four : AtMostFour (host fun z => P.graph (G z) regular) :=
  (Stretch.scope h.fits h.lengths h.scope.some).four

theorem cubic (hr : regular = true) (z : Cube I) :
    Cubic (P.graph (G z) regular) := by
  subst regular
  exact Stretch.cubic (h.fits z) (h.lengths rfl) (h.unchanged rfl z)

end Core

end FixedHost.Rank.Graphic
