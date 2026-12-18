module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Relabel
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Use one fixed sparse host for all hard instances of the given
size. The formulation may exploit knowledge of this host.
-/
variable {V W I X : Type} {G B : SimpleGraph V} {regular : Bool} {c : ℝ}

/-- The graph promises shared by the two distance conventions. -/
structure Allowed (regular : Bool) (G : SimpleGraph V) : Prop where
  connected : G.Connected
  noBridge : ∀ e, ¬G.IsBridge e
  small : AtMostThree G
  regularity : regular = true → Cubic G

/-- All host edges can be replaced by walks of length at most eleven. -/
structure Within (B : SimpleGraph V) (regular : Bool) (G : SimpleGraph V) : Prop
    extends Allowed regular G where
  sub : G ≤ B
  short : ∀ ⦃i j⦄, B.Adj i j → G.dist i j ≤ 11

lemma Within.pull (e : W ≃ V) (h : Within B regular G) :
    Within (B.comap e) regular (G.comap e) := by
  have hc := (SimpleGraph.Iso.comap e G).connected_iff.mpr h.connected
  refine ⟨⟨hc,?_,h.small.pull e,fun hr => (h.regularity hr).pull e⟩,
    fun _ _ he => h.sub he,?_⟩
  · intro edge
    obtain ⟨i,j⟩ := edge
    rw [SimpleGraph.isBridge_iff,not_not]
    let H := G.deleteEdges {s(e i,e j)}
    have hh := h.connected.preconnected.connected_deleteEdges_of_not_isBridge
      (h.noBridge s(e i,e j))
    have ht : (H.comap e).Connected := (SimpleGraph.Iso.comap e H).connected_iff.mpr hh
    refine (ht i j).mono ?_
    intro x y he
    simp only [H,SimpleGraph.comap_adj,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,
      Sym2.eq_iff,e.injective.eq_iff] at he ⊢
    exact he
  · intro i j he
    rw [relabel_dist e h.connected]
    exact h.short he

variable [Fintype V] [Fintype W]

def Lower (c : ℝ) (regular : Bool) (Q : SimpleGraph V → Prop) : Prop :=
  ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R]
    (clip : Bool) (α : ℝ), 1 ≤ α → α ≤ threshold regular →
    (LP (prices Q clip) P R α → exp (c*Fintype.card V) ≤ Fintype.card R) ∧
    (SDP (prices Q clip) P R α → exp (c*Fintype.card V) ≤ Fintype.card R)

lemma Lower.relabel {Q : SimpleGraph V → Prop} {U : SimpleGraph W → Prop}
    (h : Lower c regular Q) (e : W ≃ V)
    (hu : ∀ G, Q G → G.Connected ∧ U (G.comap e)) :
    Lower c regular U := by
  intro P R _ _ _ clip α ha hb
  obtain ⟨hl,hs⟩ := h P R clip α ha hb
  let f : Subtype Q → Subtype U := fun G => ⟨G.val.comap e,(hu _ G.property).2⟩
  have he (G : Subtype Q) (i j : W) :
      prices U clip (f G) i j = prices Q clip G (e i) (e j) :=
    relabel_metric e (hu _ G.property).1 _ _ _
  rw [Fintype.card_congr e]
  exact ⟨fun F => hl (F.relabel e f he),fun F => hs (F.relabel e f he)⟩

lemma Lower.enlarge {Q U : SimpleGraph V → Prop}
    (h : Lower c regular Q) (hu : ∀ G, Q G → U G) :
    Lower c regular U := by
  intro P R _ _ _ clip α ha hb
  obtain ⟨hl,hs⟩ := h P R clip α ha hb
  let f : Subtype Q → Subtype U := fun G => ⟨G.val,hu _ G.property⟩
  exact ⟨fun F => hl (F.restrict f),fun F => hs (F.restrict f)⟩

lemma qualifies {m k : ℕ} {Y : Type} {A : Cube I → SimpleGraph V}
    {φ : X → Cube I} {ψ : Y → Cube I}
    (hc : Certificate A φ ψ k m regular)
    (hr : ∀ z, Robust (A z)) (hg : regular = true → ∀ z, Cubic (A z)) (z : Cube I) :
    Within (host A) regular (A z) := by
  refine ⟨⟨hc.connected _,(hr _).no_bridge,hc.degree _,fun h => hg h _⟩,
    fun _ _ ha => ⟨z,ha⟩,?_⟩
  rintro i j ⟨x,hx⟩
  exact hc.bound x z hx

end FixedHost.Rank.Graphic
