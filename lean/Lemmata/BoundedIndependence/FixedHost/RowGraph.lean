module

public import Lemmata.BoundedIndependence.FixedHost.Tile
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
Contacts and anchors of a row in the undirected graph. All counts in the
row frame below are computed from the adjacency matrix. The two terminal
sets include the contact itself, whose self-edge has weight zero.
-/
namespace FixedHost
open Finset
variable {X V : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
lemma SubtourFree.count_le (G : SubtourFree X) (x : X) (s : Finset X) :
    G.count x s ≤ s.card := by
  refine le_trans (sum_le_sum (f := G.w x) (g := fun _ => 1) (fun y _ => G.binary x y)) ?_
  simp

/-- Only geometric conditions, independent of the selected tour. -/
structure RowShape (X V : Type) [DecidableEq X] (vs : Finset V) where
  t : V → Tile X
  u : X
  v : X
  spare : X
  uOuter : Finset X
  vOuter : Finset X
  cs : Finset X
  ds : Finset X
  u_ne : u ≠ v
  c_inj : Set.InjOn (fun i => (t i).pt 2) ↑vs
  d_inj : Set.InjOn (fun i => (t i).pt 5) ↑vs
  contactsC : vs.image (fun i => (t i).pt 2) = cs
  contactsD : vs.image (fun i => (t i).pt 5) = ds
  portC : ∀ i ∈ vs, (t i).cs = insert u (insert v cs)
  portD : ∀ i ∈ vs, (t i).ds = insert u ds
  disj : Disjoint cs ds
  uSep : u ∉ cs ∧ u ∉ ds
  vSep : v ∉ cs ∧ v ∉ ds
  ou : Disjoint uOuter (insert v (cs ∪ ds))
  ov : Disjoint vOuter (insert u cs)
  ocap : uOuter.card + vOuter.card ≤ 3
  extra : spare ≠ u ∧ spare ≠ v ∧ ∀ i ∈ vs, ∀ k, spare ≠ (t i).pt k

variable {vs : Finset V}

/-- Neighborhood conditions on the retained graph. The three price exclusions
    state exactly which edges at U cannot be cheap for this right hand side. -/
structure RowGraph (G : SubtourFree X) (S : RowShape X V vs) (b : Bool) : Prop where
  wires : ∀ i, Wired G (S.t i)
  onU : ∀ x, 0 < G.w S.u x → x ∈ S.uOuter ∨ x = S.v ∨ x ∈ S.cs ∨ x ∈ S.ds
  onV : ∀ x, 0 < G.w S.v x → x ∈ S.vOuter ∨ x = S.u ∨ x ∈ S.cs
  noD : b = false → ∀ x ∈ S.ds, G.w S.u x = 0
  noC : b = true → ∀ x ∈ S.cs, G.w S.u x = 0
  noUV : b = true → G.w S.u S.v = 0

namespace RowGraph
variable {G : SubtourFree X} {S : RowShape X V vs} {b : Bool} (H : RowGraph G S b)
include H

lemma degreeU :
    G.deg S.u = G.count S.u S.uOuter + G.w S.u S.v + G.count S.u S.cs + G.count S.u S.ds := by
  have he := G.count_eq_deg (x := S.u) (S := S.uOuter ∪ insert S.v (S.cs ∪ S.ds))
    (by simpa only [mem_union,mem_insert] using H.onU)
  unfold SubtourFree.count at *
  have hv : S.v ∉ S.cs ∪ S.ds := by simp [S.vSep]
  rw [sum_union S.ou, sum_insert hv, sum_union S.disj] at he
  omega

lemma degreeV :
    G.deg S.v = G.count S.v S.vOuter + G.w S.u S.v + G.count S.v S.cs := by
  have he := G.count_eq_deg (x := S.v) (S := S.vOuter ∪ insert S.u S.cs)
    (by simpa only [mem_union,mem_insert] using H.onV)
  unfold SubtourFree.count at *
  rw [sum_union S.ov, sum_insert S.uSep.1, G.symm S.v S.u] at he
  omega

def frame (H : RowGraph G S b) : RowFrame where
  outU := G.count S.u S.uOuter
  outV := G.count S.v S.vOuter
  uv := G.w S.u S.v
  uc := G.count S.u S.cs
  ud := G.count S.u S.ds
  vc := G.count S.v S.cs
  cc := (∑ x ∈ S.cs, G.count x S.cs)/2
  dd := (∑ x ∈ S.ds, G.count x S.ds)/2
  degU := by rw [← H.degreeU]; exact G.deg_le _
  degV := by rw [← H.degreeV]; exact G.deg_le _
  cap := le_trans (Nat.add_le_add (G.count_le _ _) (G.count_le _ _)) S.ocap

lemma anchor_deficit : H.frame.deficit = G.loss S.u + G.loss S.v := by
  have h1 := H.degreeU
  have h2 := H.degreeV
  have := G.loss_add S.u
  have := G.loss_add S.v
  simp only [frame, RowFrame.deficit]
  omega

lemma countC :
    (∑ i ∈ vs, (H.wires i).readout.c) = 2*H.frame.cc + H.frame.uc + H.frame.vc := by
  have hm : (∑ i ∈ vs, (H.wires i).readout.c) =
      ∑ x ∈ S.cs, G.count x (insert S.u (insert S.v S.cs)) := by
    conv => rhs; arg 1; rw [← S.contactsC]
    rw [sum_image S.c_inj]
    refine sum_congr rfl ?_
    intro i hi
    simp only [Wired.readout, S.portC i hi]
  have hu : S.u ∉ insert S.v S.cs := by simp [S.u_ne, S.uSep]
  have hk := G.double_edges S.cs
  obtain ⟨k,hk⟩ := hk
  have hx : ∀ x, G.count x (insert S.u (insert S.v S.cs)) =
      G.w S.u x + G.w S.v x + G.count x S.cs := by
    intro x
    unfold SubtourFree.count
    rw [sum_insert hu, sum_insert S.vSep.1, G.symm x S.u, G.symm x S.v, add_assoc]
  rw [hm]
  simp only [hx,sum_add_distrib,frame]
  simp only [SubtourFree.count] at hk ⊢
  omega

lemma countD :
    (∑ i ∈ vs, (H.wires i).readout.d) = 2*H.frame.dd + H.frame.ud := by
  have hm : (∑ i ∈ vs, (H.wires i).readout.d) =
      ∑ x ∈ S.ds, G.count x (insert S.u S.ds) := by
    conv => rhs; arg 1; rw [← S.contactsD]
    rw [sum_image S.d_inj]
    refine sum_congr rfl ?_
    intro i hi
    simp only [Wired.readout, S.portD i hi]
  obtain ⟨k,hk⟩ := G.double_edges S.ds
  have hx : ∀ x, G.count x (insert S.u S.ds) =
      G.w S.u x + G.count x S.ds := by
    intro x
    unfold SubtourFree.count
    rw [sum_insert S.uSep.2, G.symm x S.u]
  rw [hm]
  simp only [hx,sum_add_distrib,frame]
  simp only [SubtourFree.count] at hk ⊢
  omega

lemma evenPrice (hb : b = false) : H.frame.ud = 0 := by
  exact sum_eq_zero (H.noD hb)

lemma oddPrice (hb : b = true) : H.frame.uv + H.frame.uc = 0 := by
  exact Nat.add_eq_zero_iff.mpr ⟨H.noUV hb, sum_eq_zero (H.noC hb)⟩

end RowGraph
end FixedHost
