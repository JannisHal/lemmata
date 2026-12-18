module

public import Lemmata.PerfectComm.Deterministic.Time.High
public import Lemmata.PerfectComm.Deterministic.Slot

@[expose] public section

/-! Computing the two ordered triangle searches for each selected
anchor triple, and the union of the regions across a lane. -/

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

omit [∀ i, Fintype (α i)] in
theorem Known.lane {l : ∀ i, Logbook (α i)} (h : Known s l) (b : Known s e) :
    Known s (fun i => StabGen.lane (l i) (e i)) := by
  have P := h.listFilter (fun i t => t.1 == e i)
    (fun {_ _ _} d {_} m _ => (m.fst.eq (b.pull d)).known.congr (fun _ => by apply Bool.eq_iff_iff.mpr; simp))
  exact (P.map (fun _ => Prod.snd) (fun {_ _ _} _ {_} k _ => k.snd)).toSet

namespace Access

theorem tri {x y z : ∀ i, α i} (g : Access s G) (a : Known s v₁) (b : Known s v₂)
    (c : Known s v₃) (u : Known s x) (v : Known s y) (w : Known s z) :
    Truth s (fun i => Anchors.Tri (G i) (v₁ i) (v₂ i) (v₃ i) (x i) (y i) (z i)) := by
  have X := (g.adj a u).and ((g.complAdj b u).and (g.complAdj c u))
  have Y := (g.adj b v).and ((g.complAdj a v).and (g.complAdj c v))
  have Z := (g.adj c w).and ((g.complAdj a w).and (g.complAdj b w))
  exact X.and (Y.and (Z.and ((g.adj u v).and ((g.adj v w).and (g.adj w u)))))

theorem triangle (g : Access s G) (k : Known s V) (a : Known s v₁) (b : Known s v₂)
    (c : Known s v₃) :
    Known s (fun i => Anchors.find (G i) (V i) (v₁ i) (v₂ i) (v₃ i)) := by
  have T : Known s (fun i => Anchors.triangles (G i) (V i) (v₁ i) (v₂ i) (v₃ i)) := by
    unfold Anchors.triangles
    apply Known.image
    · apply (k.product (k.product k)).filter
      intro J t f d z m _
      exact (g.pull d).tri (a.pull d) (b.pull d) (c.pull d) m.fst m.snd.fst m.snd.snd
    · intro J t f d z m _
      exact (m.fst.pair m.snd.lex).lex
  unfold Anchors.find
  dsimp only
  apply Known.dite T.nonempty
  · intro J t f d e
    have H := ((T.pull d).least e).unlex
    exact H.fst.insert (H.snd.unlex.fst.insert H.snd.unlex.snd.singleton)
  · intro J t f d _
    exact Known.empty t _

theorem cut (g : Access s G) (k : Known s V) (a : Known s v₁) (b : Known s v₂)
    (c : Known s v₃) :
    Known s (fun i => Anchors.cut (G i) (V i) (v₁ i) (v₂ i) (v₃ i)) := by
  have X := g.shadow k (g.triangle k a b c)
  exact X.union (g.shadow k (g.triangle (k.diff X) a b c))

theorem target (g : Access s G) (k : Known s V) (l : Known s D) :
    Known s (fun i => Anchors.target (G i) (V i) (D i)) := by
  have triples : Known s (fun i => Anchors.triples (D i)) := by
    apply (l.product (l.product l)).filter
    intro J t f d u m _
    exact ((m.snd.fst.leCode m.fst).not.congr (fun _ => not_le)).and
      ((m.snd.snd.leCode m.fst).not.congr (fun _ => not_le))
  exact (g.shadow k l).diff (triples.biUnion _
    (fun {_ _ _} d {_} m _ => (g.pull d).cut (k.pull d) m.fst m.snd.fst m.snd.snd))

theorem region (g : Access s G) (k : Known s L) (l : Known s D) :
    Known s (fun i => Anchors.region (G i) (L i) (D i)) :=
  k.biUnion _ (fun {_ _ _} d {_} m _ => (g.pull d).target m (l.pull d))

theorem cold (g : Access s G) (h : Known s μ) (k : Known s V) (q : Known s r) :
    Known s (fun i => High.cold (G i) (μ i) (V i) (r i)) :=
  k.diff (g.hot h k q)

theorem heavy {C : I → Slot} (g : Access s G) (q : Known s (fun i => (C i).θ))
    (k : Known s X) (l : Known s V) (h : Known s μ) :
    Known s (fun i => (C i).heavy (G i) (X i) (V i) (μ i)) := by
  have R := q.mul (h.mass g.verts)
  unfold Slot.heavy
  apply k.filter
  intro J t f d u m _
  exact (R.pull d).lt ((g.pull d).deg (h.pull d) (l.pull d) m)

end Access
end Lemmata.PerfectComm.StabGen.Time
