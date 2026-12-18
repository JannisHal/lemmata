module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Concrete
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Transfer prices and feasible points along arbitrary city labels.
The same reasoning applies to affine LP and real SDP cost maps.
-/
variable {V W X Y P R : Type} {G H : SimpleGraph V} (e : W ≃ V)

lemma relabel_dist (h : G.Connected) (i j : W) :
    (G.comap e).dist i j = G.dist (e i) (e j) := by
  let f := SimpleGraph.Iso.comap e G
  have hc : (G.comap e).Connected := f.connected_iff.mpr h
  apply le_antisymm
  · obtain ⟨p,hp⟩ := (h (e i) (e j)).exists_walk_length_eq_dist
    have hh := SimpleGraph.dist_le (p.map f.symm.toHom)
    rw [SimpleGraph.Walk.length_map,hp] at hh
    change (G.comap e).dist (e.symm (e i)) (e.symm (e j)) ≤ _ at hh
    simpa using hh
  · obtain ⟨p,hp⟩ := (hc i j).exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (p.map f.toHom)).trans (by rw [SimpleGraph.Walk.length_map,hp])

lemma relabel_metric (h : G.Connected) (clip : Bool) (i j : W) :
    metric clip (G.comap e) i j = metric clip G (e i) (e j) := by
  simp only [metric,relabel_dist e h]

lemma AtMostThree.pull (h : AtMostThree G) : AtMostThree (G.comap e) := by
  intro i
  obtain ⟨U,hu,h⟩ := h (e i)
  exact ⟨U.map e.symm.toEmbedding,by rwa [card_map],
    fun j hj => mem_map_equiv.mpr (h _ hj)⟩

lemma AtMostFour.pull (h : AtMostFour G) : AtMostFour (G.comap e) := by
  intro i
  obtain ⟨U,hu,h⟩ := h (e i)
  exact ⟨U.map e.symm.toEmbedding,by rwa [card_map],
    fun j hj => mem_map_equiv.mpr (h _ hj)⟩

lemma Cubic.pull (h : Cubic G) : Cubic (G.comap e) := by
  intro i
  obtain ⟨U,hu,h⟩ := h (e i)
  exact ⟨U.map e.symm.toEmbedding,by rwa [card_map],
    fun j => (h (e j)).trans (mem_map_equiv (f := e.symm)).symm⟩

lemma Robust.pull (h : Robust G) : Robust (G.comap e) := by
  intro q hq i j
  have he : Thin G (q ∘ e.symm) := by
    refine hq.pull e.symm.injective ?_
    intro x y he
    simpa only [SimpleGraph.comap_adj,e.apply_symm_apply] using he
  simpa only [Function.comp_apply,e.symm_apply_apply] using h _ he (e i) (e j)

variable [Fintype W] [Fintype V] {α : ℝ} [AddCommGroup P] [Module ℝ P]
    {L : X → Distance V} {M : Y → Distance W} {ok : P → Prop}

lemma twice_relabel (l : Distance V) (m : Distance W)
    (he : ∀ i j, m i j = l (e i) (e j)) (C : Circuit V) :
    twice m (C.pull e) = twice l C := by
  unfold twice
  rw [← Equiv.sum_comp e (fun x => ∑ y, l x y * C.w x y)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e (fun y => l (e i) y * C.w (e i) y)]
  exact sum_congr rfl fun j _ => by rw [he]; rfl

def Data.relabel (D : Data M ok α) (f : X → Y)
    (he : ∀ x i j, M (f x) i j = L x (e i) (e j)) : Data L ok α where
  point C := D.point (C.pull e)
  price x := D.price (f x)
  feasible C := D.feasible _
  exact_on x C := (D.exact_on _ _).trans (twice_relabel e _ _ (he x) C)
  guarantee x p hp := by
    obtain ⟨C,hC⟩ := D.guarantee (f x) p hp
    refine ⟨C.pull e.symm,le_trans (twice_relabel e.symm _ _ ?_ C).le hC⟩
    intro i j
    rw [he,e.apply_symm_apply,e.apply_symm_apply]

def LP.relabel (F : LP M P R α) (f : X → Y)
    (he : ∀ x i j, M (f x) i j = L x (e i) (e j)) : LP L P R α :=
  ⟨F.H,F.data.relabel e f he⟩

def SDP.relabel (F : SDP M P R α) (f : X → Y)
    (he : ∀ x i j, M (f x) i j = L x (e i) (e j)) : SDP L P R α :=
  ⟨F.pencil,F.data.relabel e f he⟩

end FixedHost.Rank.Graphic
