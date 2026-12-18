module

public import Lemmata.BoundedIndependence.FixedHost.Phase
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
Each variable has a list of occurrences. Score labelings by the number of
changes on the lists. Membership in a far translate will be proved by counting.
-/
namespace FixedHost
open Finset
variable {V J X : Type} [DecidableEq V] [DecidableEq J] [DecidableEq X]
    [Fintype V] [Fintype J] [Fintype X]

structure Ordered (V J : Type) [DecidableEq V] [DecidableEq J] [Fintype J] where
  vars : J → Finset V
  used : ∀ j, (vars j).Nonempty
  ord : V → List J
  unique : ∀ v, (ord v).Nodup
  complete : ∀ v, (ord v).toFinset = univ.filter (fun j => v ∈ vars j)

namespace Ordered
variable (A : Ordered V J)

def words (x : J → V → Bool) (v : V) := (A.ord v).map (fun j => x j v)

def score (x : J → V → Bool) := ∑ v, tv (A.words x v)

def Solves (b : J → Bool) (x : J → V → Bool) : Prop :=
  ∀ j, satisfies (A.vars j) (b j) (x j)

lemma sum_slots (f : J → V → ℕ) :
    (∑ v, ((A.ord v).map (fun j => f j v)).sum) = ∑ j, ∑ v ∈ A.vars j, f j v := by
  have he : ∀ v, ((A.ord v).map (fun j => f j v)).sum =
      ∑ j, if v ∈ A.vars j then f j v else 0 := by
    intro v
    rw [← List.sum_toFinset _ (A.unique v), A.complete, sum_filter]
  simp only [he]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_filter]; simp

lemma variation {b : J → Bool} (f : J → V → Switch) (r : J → RowFrame)
    (hr : ∀ j, Realizes (A.vars j) (b j) (f j) (r j))
    (ho : ∀ j, (r j).outU + (r j).outV ≤ 2)
    (hl : ∀ v, ∃ a z, Route (fun j => f j v) a (A.ord v) z) :
    ∃ x, A.Solves b x ∧ A.score x ≤ ∑ j, rowBudget (A.vars j) (f j) (r j) := by
  choose x hx hb using fun j => (hr j).choose_word (A.used j) (ho j)
  refine ⟨x,hx,le_trans ?_ (sum_le_sum (fun j _ => hb j))⟩
  rw [← A.sum_slots (fun j i => (f j i).energy (x j i))]
  refine sum_le_sum ?_
  intro v _
  obtain ⟨a,z,h⟩ := hl v
  exact h.variation (fun j => x j v)

end Ordered

/-- Only geometric data. Each anchor has a single exterior port,
    and the guards account for all those ports without repetitions. -/
structure Strips (A : Ordered V J) (X : Type) [DecidableEq X] where
  shape : (j : J) → RowShape X V (A.vars j)
  linked : ∀ v, ∃ a z, Cable (fun j => (shape j).t v) a (A.ord v) z
  slots : ∀ j, (shape j).uOuter.card + (shape j).vOuter.card = 2
  guards : Finset X
  neighbors : X → Finset X
  guardDegree : ∀ x ∈ guards, (neighbors x).card = 2
  guardPorts : ((univ : Finset J).toList.flatMap (fun j =>
    (shape j).ports.map Prod.swap)).Subperm
    (guards.toList.flatMap fun x => (neighbors x).toList.map (fun y => (x,y)))
  separate : (((univ : Finset J).toList.flatMap (fun j => (shape j).cities)) ++
      guards.toList).Nodup

namespace Strips
variable {A : Ordered V J} (L : Strips A X)

def permits (b : J → Bool) (x y : X) : Prop :=
  (∀ j, (L.shape j).permits (b j) x y) ∧ (x ∈ L.guards → y ∈ L.neighbors x)

noncomputable def pricing (b : J → Bool) : Pricing X := by
  classical
  exact {
    cheap := fun x y => decide (L.permits b x y ∧ L.permits b y x)
    symm := fun x y => by simp [and_comm]
  }

variable (G : SubtourFree X)

def out (j : J) := G.count (L.shape j).u (L.shape j).uOuter +
        G.count (L.shape j).v (L.shape j).vOuter

omit [Fintype V] in
lemma two (j : J) : L.out G j ≤ 2 :=
  le_trans (Nat.add_le_add (G.count_le _ _) (G.count_le _ _)) (L.slots j).le

omit [Fintype V] in
lemma missing (h : ∀ x ∈ L.guards, ∀ y, 0 < G.w x y → y ∈ L.neighbors x) :
    (∑ j, (2 - L.out G j)) ≤ ∑ x ∈ L.guards, G.loss x := by
  have hle := subperm_cost G.missEdge L.guardPorts
  rw [flat_sum, flat_sum] at hle
  have hs : G.missEdge ∘ Prod.swap = G.missEdge := by
    funext p
    simp [SubtourFree.missEdge,SubtourFree.readEdge,G.symm p.2 p.1]
  simp only [List.map_map,hs] at hle
  simp only [RowShape.ports,List.map_append,List.sum_append,List.map_map,sum_list,
    Function.comp_apply,SubtourFree.missEdge,SubtourFree.readEdge] at hle
  refine le_trans (le_trans (sum_le_sum ?_) hle) (sum_le_sum ?_)
  · intro j _
    rw [sum_tsub_distrib _ (fun y _ => G.binary _ y),
        sum_tsub_distrib _ (fun y _ => G.binary _ y)]
    simp only [sum_const, smul_eq_mul, mul_one]
    have := L.slots j
    unfold out SubtourFree.count
    omega
  · intro x hx
    rw [sum_tsub_distrib _ (fun y _ => G.binary x y), sum_const_nat (m := 1) (fun _ _ => rfl),
      L.guardDegree x hx, Nat.mul_one]
    change 2 - G.count x (L.neighbors x) ≤ 2 - G.deg x
    rw [G.count_eq_deg (h x hx)]

variable {b : J → Bool}

omit [Fintype V] in
lemma budget (hr : ∀ j, RowGraph G (L.shape j) (b j))
    (h : ∀ x ∈ L.guards, ∀ y, 0 < G.w x y → y ∈ L.neighbors x) :
    (∑ j, rowBudget (A.vars j) (fun i => ((hr j).wires i).readout) (hr j).frame)
       ≤ ∑ x, G.loss x := by
  have hs := sum_le_univ_sum_of_nonneg (s :=
    (((univ : Finset J).toList.flatMap (fun j => (L.shape j).cities)) ++
    L.guards.toList).toFinset) (f := G.loss) (fun _ => Nat.zero_le _)
  rw [List.sum_toFinset _ L.separate, List.map_append, List.sum_append,
    sum_list, flat_sum] at hs
  unfold rowBudget
  rw [sum_add_distrib]
  refine le_trans (Nat.add_le_add (sum_le_sum ?_) (L.missing G h)) hs
  intro j _
  rw [(hr j).anchor_deficit]
  simp only [RowShape.cities, List.map_append, List.sum_append, flat_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map,
    sum_list, Function.comp_apply]
  apply Nat.add_le_add_left
  exact sum_le_sum fun i _ => le_of_eq ((hr j).wires i).sum_deficit

/-- Every tour of excess r yields an occurrence word of total variation ≤ 2r.
    The price list can be any symmetric subgraph of the permitted pairs. -/
theorem decode (P : Pricing X) (C : Circuit X)
    (hp : ∀ {x y}, P.cheap x y = true → L.permits b x y) :
    ∃ z, A.Solves b z ∧ 2 * Fintype.card X + A.score z ≤ C.twiceCost P := by
  let G := C.retain P
  have h : ∀ {x y}, 0 < G.w x y → L.permits b x y := by
    intro x y he
    simp only [G,Circuit.retain] at he
    split at he
    · exact hp ‹_›
    · omega
  let hr := fun j => (L.shape j).induced G (b j) (fun e => (h e).1 j)
  have hg : ∀ x ∈ L.guards, ∀ y, 0 < G.w x y → y ∈ L.neighbors x :=
    fun _ hx _ hy => (h hy).2 hx
  have hv := A.variation (fun j i => ((hr j).wires i).readout)
    (fun j => (hr j).frame) (fun j => (hr j).realizes) (L.two G) (by
      intro v
      obtain ⟨a,z,he⟩ := L.linked v
      exact ⟨_,_,he.route G (fun j => (hr j).wires v)⟩)
  obtain ⟨x,hx,hb⟩ := hv
  rw [C.payment]
  exact ⟨x,hx,Nat.add_le_add_left (le_trans hb (L.budget G hr hg)) _⟩

theorem tour_decode (b : J → Bool) (C : Circuit X) :
    ∃ z, A.Solves b z ∧ 2 * Fintype.card X + A.score z ≤ C.twiceCost (L.pricing b) := by
  classical
  exact L.decode _ _ (fun e => (of_decide_eq_true e).1)

end Strips
end FixedHost
