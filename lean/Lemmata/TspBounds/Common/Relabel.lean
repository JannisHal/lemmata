module

public import Lemmata.TspBounds.Common.Simple

@[expose] public section

namespace Lemmata.TspBounds

/-! Transport a cyclic tour or a spanning multiset under relabelling. -/
noncomputable section
namespace TspCount
open Finset
variable {V E : Type}

def Tour.map (C : Tour V) (p : Equiv.Perm V) : Tour V where
  visit := (p.symm.trans C.visit).trans p
  single := by
    intro f hf x y
    have hh := C.single (f ∘ p) (fun i => by simpa using hf (p i)) (p.symm x) (p.symm y)
    simpa using hh

lemma Tour.map_visit (C : Tour V) (p : Equiv.Perm V) (x : V) :
    (C.map p).visit (p x) = p (C.visit x) := by simp [map]

lemma Tour.cost_map [Fintype V] (C : Tour V) (p : Equiv.Perm V) (D : V → V → ℝ) :
    (C.map p).cost D = C.cost (fun x y => D (p x) (p y)) := by
  rw [cost,← Equiv.sum_comp p]
  simp only [map_visit,cost]

namespace Road
variable (G : Road V E) (p : Equiv.Perm V)

lemma adj_change (x y : V) :
    (G.change p).graph.Adj (p x) (p y) ↔ G.graph.Adj x y := by
  simp [graph,Touches,change,p.injective.eq_iff]

lemma deg_change [Fintype E] [DecidableEq V] (m : E → ℕ) (x : V) :
    (G.change p).deg m (p x) = G.deg m x := by
  simp [deg,inc,mark,change]

lemma spanning_change [Fintype E] [DecidableEq V] {m : E → ℕ} (h : (G.change p).Spanning m) :
    G.Spanning m := by
  constructor
  · intro x
    rw [← deg_change G p]
    exact h.even _
  · intro f hf x y
    have ha : (G.change p).Stable m (f ∘ p.symm) := by
      intro e he
      simpa only [change,Function.comp_apply,Equiv.symm_apply_apply] using hf e he
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h.linked _ ha (p x) (p y)

end Road
end TspCount
