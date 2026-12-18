module

public import Lemmata.PerfectComm.Deterministic.Time.Bins

@[expose] public section

/-! Generating the boundary levels and greedy covering centers. -/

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

namespace Access

theorem greedy (g : Access s G) (h : Known s μ) (k : Known s U) (l : Known s V)
    (n : Known s a) (time : Small s a) :
    Known s (fun i => Dom.greedy (G i) (μ i) (U i) (V i) (a i)) := by
  apply Known.iterate (fun i => Dom.greedy (G i) (μ i) (U i) (V i)) n time (Known.empty s α)
    (g.verts.boundedSets (fun _ _ => subset_univ _) _)
  intro J t f d j _ _ prev
  have P := l.pull d
  have L := (k.pull d).diff ((g.pull d).shadow (k.pull d) prev)
  simp only [Dom.greedy.eq_2]
  apply Known.dite P.nonempty
  · intro K w u e ne
    have least := (P.pull e).least ne
    apply Known.insert _ (prev.pull e)
    apply (P.pull e).minReal _ least
    intro M p v b x xk
    have a := b.trans (e.trans d)
    exact ((g.pull a).deg (h.pull a) (L.pull (b.trans e)) xk).neg
  · intro K w u e _
    exact prev.pull e

theorem centers (g : Access s G) (h : Known s μ) (k : Known s U) (q : Known s r)
    (n : Known s a) (time : Small s a) :
    Known s (fun i => Dom.centers (G i) (μ i) (U i) (r i) (a i)) :=
  g.greedy h (g.hot h k q) k (n.npow 2) (time.pow 2)

theorem index (g : Access s G) (h : Known s v₁) : Known s (fun i => Border.idx (v₁ i)) := by
  have aux := g.verts.filter (fun i y => enc y < enc (v₁ i))
    (fun {_ _ _} d {_} m _ => ((h.pull d).leCode m).not.congr (fun _ => not_le))
  exact aux.card.congr (fun _ => by
    unfold Border.idx
    apply congrArg Finset.card
    ext x
    simp only [mem_filter]
    rfl)

theorem pick (g : Access s G) (k : Known s V) (x : Known s v₁) :
    Known s (fun i => Border.pick (G i) (V i) (v₁ i)) :=
  (g.nbr k x).minNat (fun _ => Border.idx) x (fun {_ _ _} d {_} m => (g.pull d).index m)

theorem first (g : Access s G) (k : Known s V) (l : Known s U) (x : Known s v₁) :
    Known s (fun i => Border.first (G i) (V i) (U i) (v₁ i)) :=
  l.filter _ (fun {_ _ _} d {_} m _ => ((g.pull d).pick (k.pull d) m).eq (x.pull d))

theorem second (g : Access s G) (k : Known s V) (l : Known s U) (x : Known s v₁)
    (y : Known s v₂) :
    Known s (fun i => Border.second (G i) (V i) (U i) (v₁ i) (v₂ i)) :=
  l.filter _ (fun {_ _ _} d {_} m _ => (((g.pull d).pick (k.pull d) m).eq (y.pull d)).and
    ((g.pull d).adj (x.pull d) m).not)

theorem earlier (g : Access s G) (k : Known s V) (l : Known s U) (x : Known s v₁)
    (y : Known s v₂) :
    Known s (fun i => Border.earlier (G i) (V i) (U i) (v₁ i) (v₂ i)) := by
  unfold Border.earlier
  apply l.filter
  intro J t f d u m _
  have F := g.pull d
  exact ((F.index (F.pick (k.pull d) m)).nlt (F.index (y.pull d))).and
    (((F.adj (x.pull d) m).not).and (F.adj (y.pull d) m).not)

theorem level (g : Access s G) (h : Known s μ) (q : Known s r) (n : Known s a)
    (time : Small s a) (k : Known s V) (l : Known s U) :
    Known s (fun i => Border.level (G i) (μ i) (r i) (a i) (V i) (U i)) := by
  have P := (k.product k).filter (fun _ z => Border.idx z.2 < Border.idx z.1)
    (fun {_ _ _} d {_} m _ => ((g.pull d).index m.snd).nlt ((g.pull d).index m.fst))
  have N := k.image (fun i => Weighted.nbr (G i) (U i))
    (fun {_ _ _} d {_} m _ => (g.pull d).nbr (l.pull d) m)
  unfold Border.level
  dsimp only
  apply (Known.empty s α).insert
  apply N.union
  apply P.biUnion
  intro J t f d u m _
  have F := g.pull d
  have B := F.collect (h.pull d) (q.pull d) (n.pull d) (time.pull d)
    (F.first (k.pull d) (l.pull d) m.fst)
    (F.second (k.pull d) (l.pull d) m.fst m.snd)
    (F.earlier (k.pull d) (l.pull d) m.fst m.snd)
  apply B.image
  intro K w v e y z _
  exact ((F.nbr (l.pull d) m.fst).pull e).union (((F.nbr (l.pull d) m.snd).pull e).union z)

end Access
end Lemmata.PerfectComm.StabGen.Time
