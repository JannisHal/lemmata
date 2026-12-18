module

public import Lemmata.BoundedIndependence.FixedHost.RowCut
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
A layout is wiring data for the metric, independent of the tour. In particular
the permutation of ports describes undirected incidence, with no numerical
conditions on the charges. Extra degree-two guards implement arbitrary padding.
-/
namespace FixedHost
open Finset
variable {V J X : Type} [DecidableEq V] [DecidableEq J] [DecidableEq X]
    [Fintype V] [Fintype J] [Fintype X]

section Lists
variable {I K : Type}

lemma sum_list (s : Finset I) (f : I → ℕ) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  classical
  simpa only [toList_toFinset] using (List.sum_toFinset f s.nodup_toList).symm

lemma flat_sum (s : Finset I) (L : I → List K) (f : K → ℕ) :
    ((s.toList.flatMap L).map f).sum = ∑ i ∈ s, ((L i).map f).sum := by
  rw [← sum_list]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rfl

lemma subperm_cost (f : I → ℕ) {a b : List I} (h : a.Subperm b) :
    (a.map f).sum ≤ (b.map f).sum := by
  obtain ⟨l,hp,hs⟩ := List.subperm_iff.mp h
  rw [← (hp.map f).sum_eq]
  exact (hs.map f).sum_le_sum (fun _ _ => Nat.zero_le _)

end Lists

def Cable (f : J → Tile X) : X × X → List J → X × X → Prop
  | a, [], z => a = z
  | a, j :: tail, z =>
    a = ((f j).before, (f j).pt 0) ∧ Cable f ((f j).pt 7, (f j).after) tail z

def SubtourFree.readEdge (G : SubtourFree X) (p : X × X) := G.w p.1 p.2
def SubtourFree.missEdge (G : SubtourFree X) (p : X × X) := 1 - G.readEdge p

omit [DecidableEq J] [Fintype J] in
lemma Cable.route {f : J → Tile X} {a z : X × X} {l : List J} (h : Cable f a l z)
    (G : SubtourFree X) (hf : ∀ j, Wired G (f j)) :
    Route (fun j => (hf j).readout) (G.readEdge a) l (G.readEdge z) := by
  induction l generalizing a with
  | nil => simp only [Cable] at h; subst a; rfl
  | cons j l ih =>
    obtain ⟨rfl,h'⟩ := h
    exact ⟨G.symm _ _, ih h'⟩

noncomputable def RowShape.cities {vs : Finset V} (S : RowShape X V vs) : List X :=
  [S.u, S.v] ++ vs.toList.flatMap (fun i =>
    (univ : Finset (Fin 8)).toList.map (S.t i).pt)

noncomputable def RowShape.ports {vs : Finset V} (S : RowShape X V vs) : List (X × X) :=
  S.uOuter.toList.map (fun x => (S.u,x)) ++ S.vOuter.toList.map (fun x => (S.v,x))

structure Layout (A : Host V J) (X : Type) [DecidableEq X] where
  shape : (j : J) → RowShape X V (A.vars j)
  ord : V → List J
  unique : ∀ v, (ord v).Nodup
  complete : ∀ v, (ord v).toFinset = A.occ v
  start : V → X × X
  finish : V → X × X
  linked : ∀ v, Cable (fun j => (shape j).t v) (start v) (ord v) (finish v)
  internal : V → List (X × X)
  left : V → X × X
  right : V → X × X
  /-- Enumerate anchor ports. Guard links point out of the guard.
      A bypass or ordinary inter-row link appears in both directions. -/
  wiring : ∀ v, ((A.block v).toList.flatMap (fun j => (shape j).ports)).Perm
    ([start v, (finish v).swap, (left v).swap, (right v).swap] ++
       internal v ++ (internal v).map Prod.swap)
  guards : Finset X
  neighbors : X → Finset X
  guardDegree : ∀ x ∈ guards, (neighbors x).card = 2
  guardPorts : ((univ : Finset V).toList.flatMap (fun v => [left v, right v])).Subperm
    (guards.toList.flatMap fun x => (neighbors x).toList.map (fun y => (x,y)))
  separate : (((univ : Finset J).toList.flatMap (fun j => (shape j).cities)) ++
      guards.toList).Nodup

namespace Layout
variable {A : Host V J} (L : Layout A X) (G : SubtourFree X)

def missing (v : V) := G.missEdge (L.left v) + G.missEdge (L.right v)
def inside (v : V) := ((L.internal v).map G.readEdge).sum

lemma link_count (v : V) :
    (∑ j ∈ A.block v, (G.count (L.shape j).u (L.shape j).uOuter +
        G.count (L.shape j).v (L.shape j).vOuter)) + L.missing G v =
      2 + G.readEdge (L.start v) + G.readEdge (L.finish v) + 2 * L.inside G v := by
  have he := ((L.wiring v).map G.readEdge).sum_eq
  have hrev : G.readEdge ∘ Prod.swap = G.readEdge := by
    funext p
    exact G.symm _ _
  rw [flat_sum] at he
  simp only [RowShape.ports, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.map_map, hrev, sum_list,
    Function.comp_apply] at he
  have hs : ∀ p : X × X, G.readEdge p.swap = G.readEdge p := fun p => G.symm _ _
  simp only [hs] at he
  have hcap : ∀ p : X × X, G.readEdge p ≤ 1 := fun p => G.binary _ _
  have := hcap (L.left v)
  have := hcap (L.right v)
  unfold inside missing SubtourFree.missEdge SubtourFree.count
  change (∑ j ∈ A.block v, ((∑ x ∈ (L.shape j).uOuter, G.readEdge ((L.shape j).u,x)) +
      ∑ x ∈ (L.shape j).vOuter, G.readEdge ((L.shape j).v,x))) + _ = _
  omega

lemma guard_count (h : ∀ x ∈ L.guards, ∀ y, 0 < G.w x y → y ∈ L.neighbors x) :
    (∑ v, L.missing G v) ≤ ∑ x ∈ L.guards, G.loss x := by
  have hle := subperm_cost G.missEdge L.guardPorts
  rw [flat_sum, flat_sum] at hle
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.map_map, sum_list, Function.comp_apply] at hle
  refine le_trans hle ?_
  refine sum_le_sum ?_
  intro x hx
  change (∑ y ∈ L.neighbors x, (1 - G.w x y)) ≤ _
  rw [sum_tsub_distrib _ (fun y _ => G.binary x y), sum_const_nat (m := 1) (fun _ _ => rfl),
    L.guardDegree x hx, Nat.mul_one]
  change 2 - G.count x (L.neighbors x) ≤ 2 - G.deg x
  rw [G.count_eq_deg (h x hx)]

lemma cost_budget {b : J → Bool} (hr : ∀ j, RowGraph G (L.shape j) (b j))
    (h : ∀ x ∈ L.guards, ∀ y, 0 < G.w x y → y ∈ L.neighbors x) :
    (∑ j, ((hr j).frame.deficit +
      ∑ i ∈ A.vars j, ((hr j).wires i).readout.deficit)) +
      (∑ v, L.missing G v) ≤ ∑ x, G.loss x := by
  have hs := sum_le_univ_sum_of_nonneg (s :=
    (((univ : Finset J).toList.flatMap (fun j => (L.shape j).cities)) ++
    L.guards.toList).toFinset) (f := G.loss) (fun _ => Nat.zero_le _)
  rw [List.sum_toFinset _ L.separate, List.map_append, List.sum_append,
    sum_list, flat_sum] at hs
  refine le_trans (Nat.add_le_add (sum_le_sum ?_) (L.guard_count G h)) hs
  intro j _
  rw [(hr j).anchor_deficit]
  simp only [RowShape.cities, List.map_append, List.sum_append, flat_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map,
    sum_list, Function.comp_apply]
  apply Nat.add_le_add_left
  exact sum_le_sum fun i _ => le_of_eq ((hr j).wires i).sum_deficit

def ledger {b : J → Bool} (hr : ∀ j, RowGraph G (L.shape j) (b j))
    (h : ∀ x ∈ L.guards, ∀ y, 0 < G.w x y → y ∈ L.neighbors x)
    {r : ℕ} (payment : (∑ x, G.loss x) ≤ 2*r) : Ledger A b r where
  s j i := ((hr j).wires i).readout
  row j := (hr j).frame
  law j := (hr j).realizes
  ord := L.ord
  unique := L.unique
  complete := L.complete
  start v := G.readEdge (L.start v)
  finish v := G.readEdge (L.finish v)
  aligned v := (L.linked v).route G (fun j => (hr j).wires v)
  missing := L.missing G
  inner := L.inside G
  links v := L.link_count G v
  budget := le_trans (L.cost_budget G hr h) payment

end Layout
end FixedHost
