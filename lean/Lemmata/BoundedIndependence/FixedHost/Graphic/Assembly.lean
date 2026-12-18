module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Factor
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
It suffices to assign nonnegative integer weights to the vertices
so every nonempty union of cycles has weight at least g. This can
be checked on the undirected 2-factor before choosing orientations.
-/
variable {V : Type} {G : SimpleGraph V} {q : V → ℕ} {g : ℕ}

namespace Factor
variable (F : Factor G)

def Closed (S : Finset V) : Prop := ∀ i ∈ S, ∀ j ∈ F.nb i, j ∈ S

def CoverCharge (g : ℕ) (q : V → ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → F.Closed S → g ≤ ∑ i ∈ S, q i

lemma closed {p : Equiv.Perm V} (hp : ∀ i, p i ∈ F.nb i)
    (hne : ∀ i, p i ≠ p.symm i) {S : Finset V} (hs : Stable p S) : F.Closed S := by
  intro i hi j hj
  have hh : p.symm i ∈ F.nb i := by
    apply F.symm
    simpa using hp (p.symm i)
  rcases F.cases_two (hp i) hh (hne i) hj with rfl|rfl
  · exact (hs i).mpr hi
  · exact (hs.symm i).mpr hi

variable [Fintype V]

theorem assemble (hV : 3 ≤ Fintype.card V) (hc : G.Connected) (hg : AtMostThree G)
    (hq : F.CoverCharge g q) :
    ∃ (C : Circuit V) (n : ℕ), Short G C ∧ g*(2+n) ≤ 2*∑ i, q i ∧
      C.twiceCost (near G) = 2*(Fintype.card V+n) := by
  classical
  obtain ⟨p,hp,hne⟩ := F.orient
  exact splice (p := p) hV hc hg (fun i => F.sub (hp i)) hne
    (fun S hs ht => hq S hs (F.closed hp hne ht))

theorem cycles (hV : 3 ≤ Fintype.card V) (hc : G.Connected) (hg : AtMostThree G)
    (roots : Finset V) (h : ∀ S, S.Nonempty → F.Closed S → ∃ i ∈ S, i ∈ roots) :
    ∃ C : Circuit V, Short G C ∧
      C.twiceCost (near G) + 4 ≤ 2*(Fintype.card V+2*roots.card) := by
  classical
  let f := fun i => if i ∈ roots then 1 else 0
  have hh : F.CoverCharge 1 f := by
    intro S hn ht
    obtain ⟨i,hi,hr⟩ := h S hn ht
    exact le_trans (by simp [f,hr] : 1 ≤ f i) (single_le_sum (fun _ _ => Nat.zero_le _) hi)
  obtain ⟨C,n,hs,hb,he⟩ := F.assemble hV hc hg hh
  have hf : ∑ i, f i = roots.card := by simp [f]
  rw [hf] at hb
  exact ⟨C,hs,by omega⟩

end Factor

end FixedHost.Rank.Graphic
