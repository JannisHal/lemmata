module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Numbers
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
These are the remaining finite hypotheses for the graphic bound.
The hard distribution, the graph, and the promise are allowed to
depend on the number of cities. All constants are uniform in that size.
-/
variable {I V X Y : Type} [DecidableEq I] [Fintype V] {α κ : ℝ} {k m d : ℕ}
    {regular : Bool} {G : Cube I → SimpleGraph V} {φ : X → Cube I} {ψ : Y → Cube I}

structure Certificate (G : Cube I → SimpleGraph V) (φ : X → Cube I) (ψ : Y → Cube I)
    (k m : ℕ) (regular : Bool) : Prop where
  size : Size (Fintype.card V) m regular
  scope : Nonempty (Scope G 5 k)
  connected : ∀ z, (G z).Connected
  degree : ∀ z, AtMostThree (G z)
  bound : ∀ x y, ∀ ⦃i j⦄, (G x).Adj i j → (G y).dist i j ≤ 11
  no : ∀ x, ∀ C : Circuit V,
    20000*Fintype.card V+4238*m ≤ 10000*C.twiceCost (near (G (φ x)))
  yes : ∀ y, ∃ (F : Factor (G (ψ y))) (g : ℕ) (q : V → ℕ),
    0 < g ∧ F.CoverCharge g q ∧ 500000*(∑ i, q i) ≤ 7*m*g

omit [DecidableEq I] in
theorem Certificate.family (h : Certificate G φ ψ k m regular) (ha : α ≤ threshold regular) :
    Family G φ ψ 5 k 11 α beta gamma := by
  refine ⟨h.scope,h.connected,h.bound,fun x C => h.size.no ha (h.no x C),?_⟩
  intro y
  obtain ⟨F,g,q,hg,hc,hq⟩ := h.yes y
  obtain ⟨C,n,hs,hn,he⟩ := F.assemble h.size.three (h.connected _) (h.degree _) hc
  exact ⟨C,hs,by rw [he]; exact h.size.yes hg hq hn⟩

theorem certified (k : ℕ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    ∀ (I V X Y P R : Type) [DecidableEq I] [Fintype I] [Fintype V]
      [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [AddCommGroup P] [Module ℝ P]
      [Fintype R] (α : ℝ) (d m : ℕ) (G : Cube I → SimpleGraph V)
      (φ : X → Cube I) (ψ : Y → Cube I) (Q : SimpleGraph V → Prop)
      (regular clip : Bool),
      N₀ ≤ Fintype.card V → 1 ≤ α → α ≤ threshold regular → κ*Fintype.card V ≤ d →
      UniformTo φ (2*d) → UniformTo ψ (2*d) → Certificate G φ ψ k m regular →
      (∀ x, Q (G (φ x))) →
        (LP (prices Q clip) P R α → exp (c*Fintype.card V) ≤ Fintype.card R) ∧
        (SDP (prices Q clip) P R α → exp (c*Fintype.card V) ≤ Fintype.card R) := by
  obtain ⟨c,hc,N₀,h₀⟩ := transfer 5 k (by decide : 0 < 11) hκ positive separation
  refine ⟨c,hc,N₀,?_⟩
  intro I V X Y P R _ _ _ _ _ _ _ _ _ _ α d m G φ ψ Q reg clip hN ha hb hd hφ hψ H hq
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) H.size.three)
  exact h₀ I V X Y P R α d G φ ψ Q clip hN ha hd hφ hψ (H.family hb) hq

end FixedHost.Rank.Graphic
