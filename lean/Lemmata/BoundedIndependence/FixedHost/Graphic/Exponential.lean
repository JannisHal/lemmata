module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Instances
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Unconditional exponential LP and real SDP lower bounds for the
two metrics on bridgeless degree-three graphs. For every size
there is one common host of maximum degree four. Even a formulation
tailored to this host is subject to the lower bound.
-/
variable {J E X : Type} [DecidableEq E] [DecidableEq J] [Fintype E] [Fintype J]
    {F : Frame J E X} {D : Fill J} {c : ℝ} {N : ℕ} {regular : Bool}

theorem Instances.labelled (h : Instances F D c N regular) :
    ∃ B : SimpleGraph (Fin N), AtMostFour B ∧ Lower c regular (Within B regular) := by
  let e := (Fintype.equivFinOfCardEq h.size).symm
  refine ⟨(host (F.graphs D h.σ)).comap e,h.hostFour.pull e,h.lower.relabel e ?_⟩
  rintro G ⟨z,rfl⟩
  exact ⟨(h.within z).connected,(h.within z).pull e⟩

def FixedUnion : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (regular : Bool),
    N₀ ≤ N → (regular = true → N%2 = 0) →
    ∃ B : SimpleGraph (Fin N), AtMostFour B ∧ Lower c regular (Within B regular)

theorem Concrete.fixed {H : Type} [Group H] [Fintype H] [DecidableEq H] {l g : ℕ}
    (A : Paired.Alphabet H g) (hl : l = Paired.Layered.steps) (hg : 100000000 ≤ g) :
    FixedUnion := by
  obtain ⟨c,hc,N₀,h₀⟩ := Concrete.family A hl hg
  refine ⟨c,hc,N₀,?_⟩
  intro N reg hN hz
  obtain ⟨n,F,D,⟨h⟩⟩ := h₀ N reg hN hz
  exact h.labelled

theorem fixed_union :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (regular : Bool),
      N₀ ≤ N → (regular = true → N%2 = 0) →
      ∃ B : SimpleGraph (Fin N), AtMostFour B ∧ Lower c regular (Within B regular) := by
  classical
  exact Concrete.fixed (Paired.Ball.alphabet 100000000) rfl le_rfl

theorem exponential_graphic :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (regular : Bool),
      N₀ ≤ N → (regular = true → N%2 = 0) →
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R]
        (clip : Bool) (α : ℝ), 1 ≤ α → α ≤ (if regular then 1.00353 else 1.00588) →
        (LP (prices (V := Fin N) (Allowed regular) clip) P R α → exp (c*N) ≤ Fintype.card R) ∧
        (SDP (prices (V := Fin N) (Allowed regular) clip) P R α → exp (c*N) ≤ Fintype.card R) := by
  obtain ⟨c,hc,N₀,h₀⟩ := fixed_union
  refine ⟨c,hc,N₀,?_⟩
  intro N reg hN hz P R _ _ _ clip α ha hb
  obtain ⟨B,_,hB⟩ := h₀ N reg hN hz
  have hh : Lower c reg (Allowed (V := Fin N) reg) := hB.enlarge fun _ h => h.toAllowed
  simpa only [Fintype.card_fin] using hh P R clip α ha hb

end FixedHost.Rank.Graphic
