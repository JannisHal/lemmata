module

public import Lemmata.PerfectComm.Deterministic.Time.Choices

@[expose] public section

/-! Graph operations are filters, sums and lookups on the input tables. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

open Lemmata.PerfectComm Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable [∀ i, Fintype (α i)] {G : ∀ i, SimpleGraph (α i)}
  {U V X Y Z D : ∀ i, Finset (α i)} {L : ∀ i, Finset (Finset (α i))}
  {v₁ v₂ v₃ : ∀ i, α i} {μ ν : ∀ i, α i → ℝ} {r z : I → ℝ} {e : I → Bool}

def edges {A : Type} [Fintype A] (H : SimpleGraph A) : Finset (A × A) :=
  univ.filter (fun t => H.Adj t.1 t.2)

structure Access (s : World I) {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
    (G : ∀ i, SimpleGraph (α i)) : Prop where
  verts : Known s (fun i => (univ : Finset (α i)))
  table : Known s (fun i => edges (G i))

theorem Known.mass (h : Known s μ) (k : Known s V) :
    Known s (fun i => Weighted.mass (μ i) (V i)) :=
  k.sum μ (fun {_ _ _} d {_} m _ => (h.pull d).lookup m)

namespace Access

theorem pull (h : Access s G) (r : Refines t s f) : Access t (fun j => G (f j)) :=
  ⟨h.verts.pull r,h.table.pull r⟩

theorem adj (h : Access s G) (x : Known s v₁) (y : Known s v₂) :
    Truth s (fun i => (G i).Adj (v₁ i) (v₂ i)) :=
  ((x.pair y).mem h.table).congr (fun _ => by simp [edges])

theorem complAdj (h : Access s G) (x : Known s v₁) (y : Known s v₂) :
    Truth s (fun i => (G i)ᶜ.Adj (v₁ i) (v₂ i)) :=
  ((x.ne y).and (h.adj x y).not).congr (fun _ => (SimpleGraph.compl_adj ..).symm)

theorem compl (h : Access s G) : Access s (fun i => (G i)ᶜ) :=
  ⟨h.verts,by
    have aux := (h.verts.univProd h.verts).filter (fun i z => (G i)ᶜ.Adj z.1 z.2)
      (fun {_ _ _} d {_} m _ => (h.pull d).complAdj m.fst m.snd)
    exact aux.congr (fun _ => by ext; simp [edges])⟩

theorem color (h : Access s G) (b : Known s e) :
    Access s (fun i => Weighted.color (G i) (e i)) :=
  ⟨h.verts,(Known.ite b.isTrue h.table h.compl.table).congr
    (fun i => by cases eq : e i <;> simp [Weighted.color])⟩

theorem clique (h : Access s G) (k : Known s V) :
    Truth s (fun i => (G i).IsClique (V i : Set (α i))) := by
  have b := k.all (fun i x => ∀ y ∈ V i, x ≠ y → (G i).Adj x y)
    (fun {_ _ f} d {x} m _ => (k.pull d).all (fun j y => x j ≠ y → (G (f j)).Adj (x j) y)
      (fun {_ _ _} d' {_} n _ => ((m.pull d').ne n).imp ((h.pull (d'.trans d)).adj (m.pull d') n)))
  exact b

theorem indep (h : Access s G) (k : Known s V) :
    Truth s (fun i => (G i).IsIndepSet (V i : Set (α i))) :=
  (h.compl.clique k).congr (fun _ => by simp)

theorem nbr (h : Access s G) (k : Known s V) (x : Known s v₁) :
    Known s (fun i => Weighted.nbr (G i) (V i) (v₁ i)) :=
  k.filter _ (fun {_ _ _} d {_} m _ => (h.pull d).adj (x.pull d) m)

theorem deg (h : Access s G) (p : Known s μ) (k : Known s V) (x : Known s v₁) :
    Known s (fun i => Weighted.deg (G i) (μ i) (V i) (v₁ i)) :=
  p.mass (h.nbr k x)

theorem shadow (h : Access s G) (k : Known s V) (l : Known s U) :
    Known s (fun i => Weighted.shadow (G i) (V i) (U i)) := by
  unfold Weighted.shadow
  apply k.filter
  intro J t f d y m _
  apply (l.pull d).any
  intro K w g d' x n _
  exact (h.pull (d'.trans d)).adj n (m.pull d')

theorem sparse (h : Access s G) (p : Known s μ) (k : Known s V) (z : Known s r) :
    Truth s (fun i => Sparse (G i) (μ i) (V i) (r i)) := by
  unfold Sparse
  apply k.all
  intro J t f d x m _
  exact ((h.pull d).deg (p.pull d) (k.pull d) m).le (z.pull d)

theorem hot (h : Access s G) (p : Known s μ) (k : Known s V) (z : Known s r) :
    Known s (fun i => Iterated.hot (G i) (μ i) (V i) (r i)) := by
  unfold Iterated.hot
  apply k.filter
  intro J t f d x m _
  exact (z.pull d).lt ((h.pull d).deg (p.pull d) (k.pull d) m)

theorem joint (h : Access s G) (k : Known s V) (x : Known s v₁) (y : Known s v₂) :
    Known s (fun i => Sides.joint (G i) (V i) (v₁ i) (v₂ i)) := by
  unfold Sides.joint
  apply k.filter
  intro J t f d z m _
  exact ((h.pull d).adj (x.pull d) m).and ((h.pull d).adj (y.pull d) m)

end Access

theorem Truth.bit (h : Truth s p) : Known s (fun i => Lemmata.PerfectComm.bit (p i)) :=
  Known.ite h (Known.nat s 1) (Known.nat s 0)

end Lemmata.PerfectComm.StabGen.Time
