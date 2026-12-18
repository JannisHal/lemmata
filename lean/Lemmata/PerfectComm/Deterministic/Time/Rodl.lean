module

public import Lemmata.PerfectComm.Deterministic.Time.Anchors
public import Lemmata.PerfectComm.Deterministic.Base

@[expose] public section

/-! The depth of the weighted sparse-set routine is a fixed constant
of the program. Its recursive calls here are finite inlinings. -/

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

theorem Known.trimWeight (h : Known s μ) (k : Known s U) (q : Known s r) :
    Known s (fun i => StabGen.trim (μ i) (r i) (U i)) :=
  k.trim q _ (fun {_ _ _} d {_} m => (h.pull d).lookup m)

theorem Known.scale (h : Known s r) (g : Known s z) :
    Known s (fun i => Weak.scale (r i) (z i)) := by
  have C : Known s (fun _ => (100:ℝ)) := by simpa using Known.real s 100
  exact ((C.mul h).mul h).mul (g.add (Known.one _))

theorem Known.levels (h : Known s r) : Known s (fun i => Weak.levels (r i)) := by
  have v := h.scale (Known.one s)
  have w := h.scale v
  exact (Known.one s).insert (v.insert (w.insert (h.scale w).singleton))

theorem Known.ratio (s : World I) (d : ℕ) : Known s (fun _ => Weak.ratio d) := by
  induction d with
  | zero => exact Known.one s
  | succ d ih => exact ih.scale (ih.scale (ih.scale (ih.scale (Known.one _))))

theorem Known.fraction (s : World I) (d : ℕ) : Known s (fun _ => Weak.fraction d) :=
  (Known.one s).div (Known.ratio s (d+d))

namespace Access

theorem sides {c : I → ℝ} (g : Access s G) (h : Known s μ) (k : Known s U) (l : Known s Y)
    (p : Known s r) (q : Known s z) (v : Known s c) :
    Known s (fun i => Weak.sides (G i) (μ i) (U i) (Y i) (r i) (z i) (c i)) := by
  have three : Known s (fun _ => (3:ℝ)) := by simpa using Known.real s 3
  have A := h.trimWeight (k.filter
    (fun i x => Weighted.deg (G i) (μ i) (Y i) x < z i*c i)
    (fun {_ _ _} d {_} m _ => ((g.pull d).deg (h.pull d) (l.pull d) m).lt ((q.mul v).pull d)))
    (((Known.two s).mul p).mul v)
  have B := l.filter
    (fun i y => c i/(3*r i) < Weighted.deg (G i) (μ i)
      (trim (μ i) (2*r i*c i) ((U i).filter fun x => Weighted.deg (G i) (μ i) (Y i) x < z i*c i)) y)
    (fun {_ _ _} d {_} m _ =>
      ((v.div (three.mul p)).pull d).lt ((g.pull d).deg (h.pull d) (A.pull d) m))
  have D := h.trimWeight (l.diff (A.union B)) (p.mul v)
  unfold Weak.sides
  dsimp only
  apply Known.insert _ D.singleton
  apply A.diff
  apply A.filter
  intro J t f d y m _
  exact (v.pull d).lt ((g.pull d).deg (h.pull d) (D.pull d) m)

theorem balls (g : Access s G) (k : Known s U) (d : ℕ) :
    Known s (fun i => Weak.balls (G i) (U i) d) := by
  induction d with
  | zero => exact k.singleton
  | succ d ih =>
    exact ih.union ((ih.product k).biUnion _ (fun {_ _ _} r {_} m _ =>
      ((g.pull r).nbr m.fst m.snd).insert ((g.compl.pull r).nbr m.fst m.snd).singleton))

theorem pool (g : Access s G) (h : Known s μ) (k : Known s U) (p : Known s r) (q : Known s z) :
    Known s (fun i => Weak.pool (G i) (μ i) (U i) (r i) (z i)) := by
  unfold Weak.pool
  apply ((g.balls k 3).product p.levels).biUnion
  intro J t f d y m _
  exact ((g.pull d).sides (h.pull d) (k.pull d) m.fst (p.pull d) m.snd (q.pull d)).union
    ((g.compl.pull d).sides (h.pull d) (k.pull d) m.fst (p.pull d) m.snd (q.pull d))

theorem crossOK (g : Access s G) (h : Known s μ) (q : Known s r) (x : Known s X)
    (y : Known s Y) :
    Truth s (fun i => Weak.crossOK (G i) (μ i) (r i) (X i) (Y i)) := by
  unfold Weak.crossOK
  apply Truth.and
  · apply x.all
    intro J t f d u m _
    exact ((g.pull d).deg (h.pull d) (y.pull d) m).le (q.pull d)
  · apply y.all
    intro J t f d u m _
    exact ((g.pull d).deg (h.pull d) (x.pull d) m).le (q.pull d)

theorem valid (g : Access s G) (h : Known s μ) (k : Known s U) (p : Known s r) (q : Known s z)
    (x : Known s X) (y : Known s Y) :
    Truth s (fun i => Weak.Valid (G i) (μ i) (U i) (r i) (z i) (X i) (Y i)) :=
  (x.subset k).and ((y.subset k).and ((x.disjoint y).and
    (((p.mul q).le (h.mass x)).and (((p.mul q).le (h.mass y)).and
      ((g.crossOK h q x y).or (g.compl.crossOK h q x y))))))

theorem splitPair (g : Access s G) (h : Known s μ) (k : Known s U) (p : Known s r)
    (q : Known s z) :
    Known s (fun i => Weak.splitPair (G i) (μ i) (U i) (r i) (z i)) := by
  have L := g.pool h k p q
  have T : Known s (fun i => Weak.splitPool (G i) (μ i) (U i) (r i) (z i)) := by
    unfold Weak.splitPool
    dsimp only
    apply Known.image
    · apply (L.product L).filter
      intro J t f d v m _
      exact (g.pull d).valid (h.pull d) (k.pull d) (p.pull d) (q.pull d) m.fst m.snd
    · intro J t f d v m _
      exact m.lex
  exact Known.dite T.nonempty (fun d e => ((T.pull d).least e).unlex)
    (fun _ _ => (Known.empty _ _).pair (Known.empty _ _))

theorem family (g : Access s G) (h : Known s μ) (q : Known s r) (d : ℕ) (k : Known s U) :
    Known s (fun i => Weak.family (G i) (μ i) (r i) d (U i)) := by
  induction d generalizing U with
  | zero => exact (h.trimWeight k q).singleton
  | succ d ih =>
    have P := g.splitPair h k (Known.ratio s d) q
    have X := ih P.fst
    have Y := ih P.snd
    exact (h.trimWeight k q).insert ((X.union Y).union (X.cross Y))

theorem weakOK (g : Access s G) (h : Known s μ) (k : Known s U) (d : ℕ) (l : Known s V) :
    Truth s (fun i => Weak.OK (G i) (μ i) (U i) d (V i)) := by
  have C : Known s (fun _ => (256:ℝ)) := by simpa using Known.real s 256
  have q := (h.mass l).div C
  exact (l.subset k).and ((((Known.fraction s d).mul (h.mass k)).le (h.mass l)).and
    ((g.sparse h l q).or (g.compl.sparse h l q)))

theorem weakPick (g : Access s G) (h : Known s μ) (k : Known s U) (d : ℕ) :
    Known s (fun i => Weak.pick (G i) (μ i) (U i) d) := by
  have C := (k.image (fun i x => ({x} : Finset (α i)))
    (fun {_ _ _} _ {_} m _ => m.singleton)).union
      (g.family h ((Known.fraction s d).mul (h.mass k)) (d+d) k)
  exact (C.filter (fun i => Weak.OK (G i) (μ i) (U i) d)
    (fun {_ _ _} r {_} m _ => (g.pull r).weakOK (h.pull r) (k.pull r) d m)).orDefault
    (Known.empty _ _)

theorem side (g : Access s G) (h : Known s μ) (k : Known s U) :
    Known s (fun i => Base.side (G i) (μ i) (U i)) := by
  have C : Known s (fun _ => (256:ℝ)) := by simpa using Known.real s 256
  exact Known.ite (g.sparse h k ((h.mass k).div C)) (Known.bool s true) (Known.bool s false)

end Access
end Lemmata.PerfectComm.StabGen.Time
