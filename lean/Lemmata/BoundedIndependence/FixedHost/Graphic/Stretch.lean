module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Contract
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Replace chosen degree-two vertices by paths. One endpoint
owns each old edge. In the regular version a perfect matching
joins antipodal vertices of each nontrivial path.
-/
structure Stretch (V : Type) where
  gap : V → ℕ
  l : V → V
  r : V → V

namespace Stretch
variable {V : Type} (P : Stretch V)

abbrev City := Σ i : V, Fin (P.gap i + 1)

def start (i : V) : P.City := ⟨i,0⟩
def finish (i : V) : P.City := ⟨i,Fin.last _⟩

lemma size [Fintype V] :
    Fintype.card P.City = (∑ i, P.gap i) + Fintype.card V := by
  simp [City,Fintype.card_sigma,sum_add_distrib]

lemma ext {x y : P.City} (hi : x.1 = y.1) (hj : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hj)

lemma same {x y : P.City} (h : P.gap x.1 = 0) (e : x.1 = y.1) : x = y := by
  have hx := x.2.isLt
  have hy := y.2.isLt
  have hg := congrArg P.gap e
  exact P.ext e (by omega)

structure Fits (G : SimpleGraph V) : Prop where
  distinct : ∀ i, 0 < P.gap i → P.l i ≠ P.r i
  neighbors : ∀ i, 0 < P.gap i → ∀ j, G.Adj i j ↔ j = P.l i ∨ j = P.r i

def EvenLengths : Prop := ∀ i, 0 < P.gap i → ∃ k, 2 ≤ k ∧ P.gap i + 1 = 2*k

def Step (x y : P.City) : Prop :=
  x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)

def Chord (x y : P.City) : Prop :=
  x.1 = y.1 ∧ ∃ k, 2 ≤ k ∧ P.gap x.1 + 1 = 2*k ∧
    (x.2.val + k = y.2.val ∨ y.2.val + k = x.2.val)

def cells : Clusters V P.City where
  cell i := ({i} : Finset V).sigma fun _ => univ
  inhabited i := ⟨P.start i,by simp [start]⟩
  unique := by
    intro i j x hi hj
    simp only [mem_sigma,mem_singleton] at hi hj
    exact hi.1.symm.trans hj.1
  cover x := ⟨x.1,by simp⟩

@[simp] lemma mem_cell (i : V) (x : P.City) : x ∈ P.cells.cell i ↔ x.1 = i := by
  simp [cells]

@[simp] lemma card_cell (i : V) : (P.cells.cell i).card = P.gap i + 1 := by
  simp [cells,card_sigma]

variable [DecidableEq V]

def port (i j : V) : P.City :=
  ⟨i,if j = P.r i then Fin.last _ else 0⟩

@[simp] lemma port_fst (i j : V) : (P.port i j).1 = i := rfl

lemma port_eq (i j : V) : P.port i j =
    if j = P.r i then P.finish i else P.start i := by
  simp only [port,finish,start]
  split <;> rfl

def Outer (G : SimpleGraph V) (x y : P.City) : Prop :=
  G.Adj x.1 y.1 ∧ x = P.port x.1 y.1 ∧ y = P.port y.1 x.1

def graph (G : SimpleGraph V) (b : Bool) : SimpleGraph P.City where
  Adj x y := P.Outer G x y ∨ P.Step x y ∨ b = true ∧ P.Chord x y
  symm := by
    constructor
    intro x y h
    rcases h with ⟨ha,hx,hy⟩|⟨he,h⟩|⟨hb,he,k,hk,hg,h⟩
    · exact .inl ⟨ha.symm,hy,hx⟩
    · exact .inr (.inl ⟨he.symm,h.symm⟩)
    · exact .inr (.inr ⟨hb,he.symm,k,hk,by rw [← he,hg],h.symm⟩)
  loopless := by
    constructor
    intro x h
    rcases h with ⟨ha,_⟩|⟨_,h⟩|⟨_,_,k,hk,_,h⟩
    · exact ha.ne rfl
    · omega
    · omega

variable {G H : SimpleGraph V} {b : Bool} {x y : P.City}

lemma exterior {i j : V} (ha : G.Adj i j) :
    (P.graph G b).Adj (P.port i j) (P.port j i) :=
  .inl ⟨ha,rfl,rfl⟩

lemma inside (h : P.Step x y) : (P.graph G b).Adj x y := .inr (.inl h)

lemma across (h : (P.graph G b).Adj x y) (hn : x.1 ≠ y.1) : P.Outer G x y := by
  rcases h with h|h|h
  · exact h
  · exact (hn h.1).elim
  · exact (hn h.2.1).elim

lemma tiny (hx : P.gap x.1 = 0) :
    (P.graph G b).Adj x y ↔ G.Adj x.1 y.1 ∧ y = P.port y.1 x.1 := by
  constructor
  · intro h
    have hh := P.across h (fun he => h.ne (P.same hx he))
    exact ⟨hh.1,hh.2.2⟩
  · rintro ⟨ha,he⟩
    exact .inl ⟨ha,P.same hx rfl,he⟩

lemma monotone (h : H ≤ G) (ha : (P.graph H false).Adj x y) :
    (P.graph G b).Adj x y := by
  rcases ha with ⟨ha,hx,hy⟩|h|h
  · exact .inl ⟨h ha,hx,hy⟩
  · exact .inr (.inl h)
  · cases h.1

end Stretch

def Supported {V : Type} [Fintype V] (G : SimpleGraph V) (D : SubtourFree V) : Prop :=
  ∀ ⦃x y⦄, 0 < D.w x y → G.Adj x y

lemma retained {V : Type} [Fintype V] (G : SimpleGraph V) (C : Circuit V) :
    Supported G (C.retain (near G)) := by
  intro i j h
  by_contra hn
  simp [Circuit.retain,near_iff,hn] at h

end FixedHost.Rank.Graphic
