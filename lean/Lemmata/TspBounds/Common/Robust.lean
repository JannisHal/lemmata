module

public import Lemmata.TspBounds.Common.Simple
public import Lemmata.TspBounds.Common.Cuts
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace Lemmata.TspBounds

/-! A graph remains connected on deleting an arbitrary indexed edge
if every cut supported on at most one edge is constant. -/
noncomputable section
namespace TspCount
open Finset SimpleGraph
variable {V E : Type}

structure Robust (G : SimpleGraph V) : Prop where
  connected : G.Connected
  noBridge : ∀ x y, G.Adj x y → ¬ G.IsBridge s(x,y)

namespace Road
variable {G : Road V E}

def Except (G : Road V E) (e : E) (f : V → Prop) :=
  ∀ a, a ≠ e → (f (G.src a) ↔ f (G.dst a))

def Resilient (G : Road V E) :=
  ∀ e f, G.Except e f → ∀ x y, f x ↔ f y

lemma Simple.robust [Nonempty E] [Nonempty V] (h : G.Simple) (hr : G.Resilient) :
    Robust G.graph := by
  constructor
  · have hl : G.Linked (fun _ => 1) := fun f hf =>
      hr (Classical.arbitrary E) f (fun a _ => hf a Nat.zero_lt_one)
    exact hl.connected
  · intro x y he
    obtain ⟨e,het⟩ := he.2
    rw [isBridge_iff,not_not]
    let H := G.graph.deleteEdges {s(x,y)}
    have hh (a) (ha : a ≠ e) : H.Adj (G.src a) (G.dst a) := by
      exact deleteEdges_adj.mpr ⟨G.adj _ (h.ne _),
        fun hx => ha (h.eq (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hx)) het)⟩
    exact (hr e (H.Reachable x) (fun a ha =>
      ⟨(·.trans (hh a ha).reachable),(·.trans (hh a ha).reachable.symm)⟩) x y).mp (.refl _)

lemma Resilient.change {f : Equiv.Perm V} (h : G.Resilient) : (G.change f).Resilient := by
  intro e g hg x y
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
    h e (g ∘ f) hg (f.symm x) (f.symm y)

variable [Fintype V] [DecidableEq V] [Fintype E] {m : E → ℕ}

lemma Linked.resilient (hl : G.Linked m) (he : ∀ v, Even (G.deg m v))
    (hm : ∀ e, m e ≤ 1) : G.Resilient := by
  intro e f hf
  apply hl f
  intro a ha
  by_cases hn : a = e
  · subst a
    exact no_single he f e (by have := hm e; omega) (fun d hd _ => hf d hd)
  exact hf a hn

end Road
end TspCount
