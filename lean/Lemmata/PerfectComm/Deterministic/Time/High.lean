module

public import Lemmata.PerfectComm.Deterministic.Time.Boundary
public import Lemmata.PerfectComm.Deterministic.Stars

@[expose] public section

/-! Generating the high-degree menu and covering a chosen entry. -/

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
theorem Known.cross {M : ∀ i, Finset (Finset (α i))} (h : Known s L) (g : Known s M) :
    Known s (fun i => Menu.cross (L i) (M i)) :=
  (h.product g).image _ (fun {_ _ _} _ {_} k _ => k.fst.union k.snd)

namespace Access

theorem highOne (g : Access s G) (h : Known s μ) (q : Known s r) (n : Known s a)
    (time : Small s a) (k : Known s V) (l : Known s U) :
    Known s (fun i => High.one (G i) (μ i) (r i) (a i) (V i) (U i)) :=
  g.level h q n time k (g.shadow l k)

theorem highThree (g : Access s G) (h : Known s μ) (q : Known s r) (n : Known s a)
    (time : Small s a) (k : Known s V) (x : Known s v₁) (l : Known s X)
    (m : Known s Y) (o : Known s Z) :
    Known s (fun i => High.three (G i) (μ i) (r i) (a i) (V i) (v₁ i) (X i) (Y i) (Z i)) := by
  have T := x.singleton.union (g.nbr k x)
  have R := k.diff T
  have R₁ := R.diff (g.shadow R l)
  have R₂ := R₁.diff (g.shadow R₁ m)
  exact T.singleton.cross ((g.highOne h q n time l R).cross
    ((g.highOne h q n time m R₁).cross (g.highOne h q n time o R₂)))

theorem reach (g : Access s G) (k : Known s V) (l : Known s U) (x : Known s v₁) :
    Known s (fun i => High.reach (G i) (V i) (U i) (v₁ i)) := by
  unfold High.reach
  apply l.filter
  intro J t f d z kz _
  apply (k.pull d).any
  intro K w u e a ka _
  apply (k.pull (e.trans d)).any
  intro M p v b y ky _
  have E := b.trans e
  have F := g.pull (E.trans d)
  exact (F.adj (x.pull (E.trans d)) (ka.pull b)).and
    ((F.adj (ka.pull b) ky).and (F.adj ky (kz.pull E)))

theorem path (g : Access s G) (k : Known s V) (x : Known s v₁) (z : Known s v₂) :
    Known s (fun i => High.path (G i) (V i) (v₁ i) (v₂ i)) := by
  have paths : Known s (fun i => High.paths (G i) (V i) (v₁ i) (v₂ i)) := by
    unfold High.paths
    apply Known.image
    · apply (k.product k).filter
      intro J t f d y m _
      have F := g.pull d
      exact (F.adj (x.pull d) m.fst).and ((F.adj m.fst m.snd).and (F.adj m.snd (z.pull d)))
    · intro J t f d y m _
      exact m.lex
  exact Known.dite paths.nonempty (fun d e => ((paths.pull d).least e).unlex)
    (fun d _ => (x.pair x).pull d)

theorem highRoot (g : Access s G) (h : Known s μ) (q : Known s r) (n : Known s a)
    (time : Small s a) (k : Known s V) (l : Known s U) (x : Known s v₁) :
    Known s (fun i => High.root (G i) (μ i) (r i) (a i) (V i) (U i) (v₁ i)) := by
  have R := g.reach k l x
  exact g.highThree h q n time k x
    (R.image _ (fun {_ _ _} d {_} m _ => ((g.pull d).path (k.pull d) (x.pull d) m).fst))
    (R.image _ (fun {_ _ _} d {_} m _ => ((g.pull d).path (k.pull d) (x.pull d) m).snd)) R

theorem high (g : Access s G) (h : Known s μ) (k : Known s V) (q : Known s r)
    (n : Known s a) (time : Small s a) :
    Known s (fun i => High.table (G i) (μ i) (V i) (r i) (a i)) := by
  have S := g.centers h k q n time
  have Z := ((g.hot h k q).diff (g.shadow k S)).singleton
  have B := S.biUnion
    (fun i => High.root (G i) (μ i) (r i) (a i) (V i) (Dom.centers (G i) (μ i) (V i) (r i) (a i)))
    (fun {_ _ _} d {_} m _ => (g.pull d).highRoot (h.pull d) (q.pull d) (n.pull d)
      (time.pull d) (k.pull d) (S.pull d) m)
  exact Known.ite (S.eq (Known.empty s α)) Z (B.cross Z)

theorem cover (g : Access s G) (h : Known s μ) (k : Known s V) (q : Known s r) (l : Known s U) :
    Known s (fun i => High.centers (G i) (μ i) (V i) (r i) (U i)) := by
  have A := l.inter (g.hot h k q)
  unfold High.centers
  apply (k.choicesConst 12).minReal _ (Known.empty s α)
  intro J t f d x m
  exact (h.pull d).mass ((A.pull d).diff ((g.pull d).shadow (k.pull d) m))

end Access
end Lemmata.PerfectComm.StabGen.Time
