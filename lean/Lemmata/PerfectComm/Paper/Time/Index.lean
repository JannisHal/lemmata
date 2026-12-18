module

public import Lemmata.PerfectComm.Paper.Det.Slot
public import Lemmata.PerfectComm.Deterministic.Time.Slot

@[expose] public section

/-! Construct the paper's high-degree menu and recover its public root and centers. -/
noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Paper

variable {I J : Type} {s : World I} {t : World J} {f : J → I}
  {a b k n m : I → ℕ} {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
  {G : ∀ i, SimpleGraph (α i)} {U V X Y D : ∀ i, Finset (α i)}
  {L : ∀ i, Finset (Finset (α i))} {μ ν : ∀ i, α i → ℝ} {r q : I → ℝ}
  {e : I → Bool} {l : ∀ i, Logbook (α i)} {R : ∀ i, α i → Finset ℕ}
  {C : I → Slot} {P : I → Plan}

theorem Access.indexFamily (g : Access s G) (w : Known s μ) (kV : Known s V) (w₀ : Known s r)
    (E : Known s a) (te : Small s a) (pe : Small s (fun i => 2^(a i)))
    (K : Known s b) (tk : Small s b) (pk : Small s (fun i => 2^(b i))) :
    Known s (fun i => Index.family (G i) (μ i) (r i) (V i) (a i) (b i)) := by
  have H := g.hot w kV (w₀.div (E.pow2 te))
  have A := g.greedy w H kV (K.nmul (E.npow2 te)) (tk.mul pe)
  have Z := H.diff (g.shadow kV A)
  unfold Index.family
  dsimp only
  apply Known.image
  · apply (Known.empty s α).insert
    apply A.biUnion
    intro J t u d x n _
    exact (g.pull d).highRoot (w.pull d) ((w₀.div (K.pow2 tk)).pull d)
      ((K.npow2 tk).pull d) (pk.pull d) (kV.pull d) (A.pull d) n
  · intro J t u d x n _
    exact (n.union (Z.pull d)).inter (H.pull d)

theorem Access.indexQuery (g : Access s G) (f : Known s e) (kv : Known s V) (ku : Known s U)
    (w : Known s μ) (w₀ : Known s r) (E : Known s a) (te : Small s a)
    (pe : Small s (fun i => 2^(a i))) (K : Known s b) (tk : Small s b)
    (pk : Small s (fun i => 2^(b i))) :
    Prepared s (fun i => Index.query (G i) (e i) (V i) (U i) (μ i) (r i) (a i) (b i)) := by
  apply Prepared.send kv f (g.indexFamily w ku w₀ E te pe K tk pk)
  intro J t u d x n _
  exact ((g.hot w ku (w₀.div (E.pow2 te))).pull d).diff n

theorem Access.selectRoot (g : Access s G) (w : Known s μ) (k : Known s V) (x : Known s X) :
    Known s (fun i => Index.select (G i) (μ i) (V i) (X i)) := by
  have pool : Known s (fun i => Index.pool (V i)) :=
    ((k.choicesConst 1).product (k.choicesConst 10)).filter _
      (fun {_ _ _} _ {_} t _ => t.fst.subset t.snd)
  apply pool.minReal _ ((Known.empty s α).pair (Known.empty s α))
  intro J t u d y n
  exact (w.pull d).mass (((x.pull d).diff n.fst).diff ((g.pull d).shadow (k.pull d) n.snd))

theorem Access.listed (g : Access s G) (w : Known s μ) (k : Known s V)
    (p : Known s r) (x : Known s X) :
    Known s (fun i => Index.listed (G i) (μ i) (V i) (r i) (X i)) :=
  x.union ((g.cold w k p).diff (g.shadow k x))

/-- The extra loop bound over the original slot parameters is k. -/
structure RootClock (s : World I) (α : I → Type) [∀ i, Fintype (α i)] (C : I → Slot)
    : Prop extends SlotClock s α C where
  kk : Known s (fun i => (C i).k)
  tk : Small s (fun i => (C i).k)
  pk : Small s (fun i => 2^(C i).k)

omit [∀ i, Codec (α i)] in
theorem RootClock.pull (c : RootClock s α C) (d : Refines t s f) :
    RootClock t (fun j => α (f j)) (fun j => C (f j)) :=
  ⟨c.toSlotClock.pull d,c.kk.pull d,c.tk.pull d,c.pk.pull d⟩

theorem Access.rootedSlot (g : Access s G) (c : RootClock s α C) (b : Known s e)
    (k : Known s V) (x : Known s X) (p : Known s U) (l : Known s L)
    (h : Known s μ) (z : Known s ν) :
    Prepared s (fun i => Det.slot (C i) (G i) (e i) (V i) (X i) (U i) (L i) (μ i) (ν i)) := by
  have H := g.heavy (C:=C) c.theta x p z
  have D := g.greedy h H p c.ks c.ts
  have T := x.diff H
  unfold Det.slot
  dsimp only
  apply (g.anchorQuery b k l D c.km c.tm c.bound).bind
  intro J t f d y m _
  have K := c.pull d
  apply ((g.pull d).indexQuery (b.pull d) m.snd.fst (T.pull d) (h.pull d)
    (Known.one _) K.ke K.te K.pow K.kk K.tk K.pk).bind
  intro W w u a v n _
  have E := a.trans d
  have desc := (g.pull E).selectRoot (h.pull E) (T.pull E) n.snd.snd
  have out := (g.pull E).listed (h.pull E) (T.pull E) (c.toSlotClock.tol.pull E) desc.fst
  exact Prepared.done n.snd.fst (out.pair ((m.snd.snd.pull a).union desc.snd))

end Lemmata.PerfectComm.StabGen.Time
