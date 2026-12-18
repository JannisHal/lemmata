module

public import Lemmata.PerfectComm.Deterministic.Sharp.Alternative
public import Lemmata.PerfectComm.Deterministic.Time.Search

@[expose] public section

/-! Uniform programs for the pivot search. The family has a fixed
construction depth, independently of the order and weights. -/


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

open StabGen.Sharp
variable {F : ∀ i, SimpleGraph (α i)}

theorem Known.flags (s : World I) : Known s (fun _ => Sharp.flags) :=
  (Known.bool s true).insert (Known.bool s false).singleton

namespace Access

theorem score (g : Access s G) (h : Known s μ) (k : Known s X)
    (b : Known s e) (x : Known s v₁) :
    Known s (fun i => Sharp.score (G i) (μ i) (X i) (e i) (v₁ i)) :=
  Known.ite b.isTrue (g.deg h k x) (g.deg h k x).neg

theorem bad (g : Access s G) (f : Access s F) (h : Known s μ) (k : Known s X)
    (l : Known s Y) (b : Known s e) :
    Known s (fun i => Sharp.bad (G i) (μ i) (X i) (Sharp.score (F i) (μ i) (Y i) (e i))) := by
  apply k.filter
  intro J t u d x n _
  apply Known.lt _ (Known.one _)
  apply (g.pull d).deg (h.pull d) _ n
  apply (k.pull d).filter
  intro K w v r y m _
  have s₁ := (f.pull d).score (h.pull d) (l.pull d) (b.pull d) n
  have q := r.trans d
  exact (s₁.pull r).le ((f.pull q).score (h.pull q) (l.pull q) (b.pull q) m)

theorem ordered (g : Access s G) (f : Access s F) (h : Known s μ) (k : Known s X)
    (l : Known s Y) : Known s (fun i => Sharp.ordered (G i) (F i) (μ i) (X i) (Y i)) := by
  apply (Known.flags s).biUnion
  intro J t u d b m _
  exact ((g.pull d).bad (f.pull d) (h.pull d) (k.pull d) (l.pull d) m).insert
    ((g.compl.pull d).bad (f.pull d) (h.pull d) (k.pull d) (l.pull d) m).singleton

theorem cuts (g : Access s G) (h : Known s μ) (k : Known s X) (l : Known s Y) :
    Known s (fun i => Sharp.cuts (G i) (μ i) (X i) (Y i)) := by
  have a : Known s (fun _ => (900:ℝ)) := by simpa using Known.real _ 900
  have b : Known s (fun _ => (1000:ℝ)) := by simpa using Known.real _ 1000
  have c : Known s (fun _ => (908000:ℝ)) := by simpa using Known.real _ 908000
  have d : Known s (fun _ => (454000:ℝ)) := by simpa using Known.real _ 454000
  have R := (a.insert (b.insert (c.insert ((h.mass l).sub d).singleton))).union
    (g.verts.image (fun i => Weighted.deg (G i) (μ i) (Y i))
      (fun {_ _ _} q {_} x _ => (g.pull q).deg (h.pull q) (l.pull q) x))
  unfold Sharp.cuts
  dsimp only
  apply Known.union
  · apply R.biUnion
    intro J t u r y m _
    apply Known.insert
    · apply (k.pull r).filter
      intro K w v q z n _
      have Q := q.trans r
      exact ((g.pull Q).deg (h.pull Q) (l.pull Q) n).le (m.pull q)
    · apply Known.singleton
      apply (k.pull r).filter
      intro K w v q z n _
      have Q := q.trans r
      exact (m.pull q).le ((g.pull Q).deg (h.pull Q) (l.pull Q) n)
  · apply g.verts.image
    intro J t u r y m _
    exact (g.pull r).nbr (k.pull r) m

theorem grow (g : Access s G) (h : Known s μ) (k : Known s X) (l : Known s Y) :
    Known s (fun i => Sharp.grow (G i) (μ i) (X i) (Y i)) :=
  (k.diff l).insert ((((g.cuts h k l).union (g.compl.cuts h k l)).union
    (g.ordered g h k l)).union (g.ordered g.compl h k l))

theorem sharpPool (g : Access s G) (h : Known s μ) (k : Known s X) (n : ℕ) :
    Known s (fun i => Sharp.pool (G i) (μ i) (X i) n) := by
  induction n with
  | zero =>
    simp only [Sharp.pool]
    exact k.insert (g.verts.image _ (fun {_ _ _} _ {_} x _ => x.singleton))
  | succ n ih =>
    simp only [Sharp.pool]
    apply ih.union
    apply (ih.product ih).biUnion
    intro J t u r y m _
    exact (g.pull r).grow (h.pull r) m.fst m.snd

theorem spot (g : Access s G) (h : Known s μ) (k : Known s X) :
    Truth s (fun i => Sharp.Spot (G i) (μ i) (X i)) := by
  have a : Known s (fun _ => (420000:ℝ)) := by simpa using Known.real _ 420000
  have b : Known s (fun _ => (1000:ℝ)) := by simpa using Known.real _ 1000
  have c : Known s (fun _ => (7300000:ℝ)) := by simpa using Known.real _ 7300000
  have d : Known s (fun _ => (562000:ℝ)) := by simpa using Known.real _ 562000
  exact ((a.le (h.mass k)).and (g.sparse h k b)).or ((c.le (h.mass k)).and (g.sparse h k d))

theorem hole (g : Access s G) (h : Known s μ) (k : Known s X) (l : Known s Y) :
    Truth s (fun i => Sharp.Hole (G i) (μ i) (X i) (Y i)) := by
  apply ((Known.one s).le (h.mass k)).and
  apply ((Known.one s).le (h.mass l)).and
  apply k.all
  intro J t u d x m _
  apply (l.pull d).all
  intro K w v r y n _
  exact (g.pull (r.trans d)).complAdj (m.pull r) n

theorem validCut {C : ∀ i, Sharp.Choice (α i)} (g : Access s G) (h : Known s μ)
    (c : Known s C) : Truth s (fun i => Sharp.valid (G i) (μ i) (C i)) := by
  have f := g.color c.snd.fst
  have cut := f.hole h c.snd.snd.fst c.snd.snd.snd
  have set := f.spot h c.snd.snd.fst
  apply Truth.cond c.fst.isTrue
  · intro J t u d z
    exact (cut.pull d).congr (fun i => by simp [Sharp.valid,z i])
  · intro J t u d z
    exact (set.pull d).congr (fun i => by simp [Sharp.valid,z i])

theorem select (g : Access s G) (h : Known s μ) (k : Known s V) :
    Known s (fun i => Sharp.select (G i) (μ i) (V i)) := by
  have L := g.sharpPool h k 32
  have F := Known.flags s
  have empty := Known.empty s α
  have b := Known.bool s false
  exact ((F.product (F.product (L.product L))).filter
    (fun i => Sharp.valid (G i) (μ i)) (fun {_ _ _} d {_} m _ =>
       (g.pull d).validCut (h.pull d) m)).orDefault (b.pair (b.pair (empty.pair empty)))

end Access
end Lemmata.PerfectComm.StabGen.Time
