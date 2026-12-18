module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Paths
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Both price conventions use identical no-instance data and the same
short yes tours. The sufficient conditions concern graph edges, the
number of nonedges of an order, and distances of at most two on
the selected inputs.
-/
variable {I V X Y P R : Type} [DecidableEq I] [Fintype V] {α β γ κ : ℝ} {D k B : ℕ}

structure Family (G : Cube I → SimpleGraph V) (φ : X → Cube I) (ψ : Y → Cube I)
    (D k B : ℕ) (α β γ : ℝ) : Prop where
  scope : Nonempty (Scope G D k)
  connected : ∀ z, (G z).Connected
  bound : ∀ x y, ∀ ⦃i j⦄, (G x).Adj i j → (G y).dist i j ≤ B
  no : ∀ x, ∀ C : Circuit V, 2*Fintype.card V*α*β ≤ (C.twiceCost (near (G (φ x))):ℝ)
  yes : ∀ y, ∃ C : Circuit V, Short (G (ψ y)) C ∧
    (C.twiceCost (near (G (ψ y))):ℝ) ≤ 2*Fintype.card V*γ

variable {G : Cube I → SimpleGraph V} {φ : X → Cube I} {ψ : Y → Cube I}

theorem Family.gap (h : Family G φ ψ D k B α β γ) (clip : Bool)
    (hB : 0 < B) (ha : 1 ≤ α) (hb : 0 ≤ β) :
    Gap (metric clip ∘ G) φ ψ (budget D k (2*B)) α β γ (2*B) := by
  obtain ⟨P⟩ := h.scope
  refine ⟨ha,hb,by positivity,fun x C => (h.no x C).trans (lower (h.connected _) C clip),?_⟩
  intro y
  obtain ⟨C,hS,hC⟩ := h.yes y
  exact ⟨C,P.selected clip h.connected h.bound hS,
    (hS.exact (h.connected _) clip).le.trans hC⟩

def prices (Q : SimpleGraph V → Prop) (clip : Bool) : Subtype Q → Distance V :=
  fun H => metric clip H.val

theorem transfer (D k : ℕ) (hB : 0 < B) (hκ : 0 < κ) (hb : 0 ≤ β) (hgap : γ < β) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    ∀ (I V X Y P R : Type) [DecidableEq I] [Fintype I] [Fintype V] [Nonempty V]
      [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [AddCommGroup P] [Module ℝ P]
      [Fintype R] (α : ℝ) (d : ℕ) (G : Cube I → SimpleGraph V)
      (φ : X → Cube I) (ψ : Y → Cube I) (Q : SimpleGraph V → Prop) (clip : Bool),
      N₀ ≤ Fintype.card V → 1 ≤ α → κ*Fintype.card V ≤ d →
      UniformTo φ (2*d) → UniformTo ψ (2*d) → Family G φ ψ D k B α β γ →
      (∀ x, Q (G (φ x))) →
        (LP (prices Q clip) P R α → exp (c*Fintype.card V) ≤ Fintype.card R) ∧
        (SDP (prices Q clip) P R α → exp (c*Fintype.card V) ≤ Fintype.card R) := by
  obtain ⟨c,hc,N₀,h₀⟩ := exponential (budget D k (2*B)) hgap
    (by positivity : 0 < (2:ℝ)*B) hκ
  refine ⟨c,hc,N₀,?_⟩
  intro I V X Y P R _ _ _ _ _ _ _ _ _ _ _ α d G φ ψ Q clip hN ha hd hφ hψ h hq
  obtain ⟨hL,hS⟩ := h₀ I V X Y P R α d _ φ ψ hN hd hφ hψ (h.gap clip hB ha hb)
  let f : X → Subtype Q := fun x => ⟨G (φ x),hq x⟩
  exact ⟨fun F => hL (F.restrict f),fun F => hS (F.restrict f)⟩

end FixedHost.Rank.Graphic
