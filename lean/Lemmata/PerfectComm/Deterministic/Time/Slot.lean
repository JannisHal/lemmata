module

public import Lemmata.PerfectComm.Deterministic.Time.Base

@[expose] public section

/-! Generating the two slot messages. A clock certificate records the
actual numerical loop bounds for a parameter tuple. -/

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
variable {l : ∀ i, Logbook (α i)} {δ : ∀ i, α i → ℕ} {R : ∀ i, α i → Finset ℕ}
variable {C : I → Slot} {P : I → Plan}

structure SlotClock (s : World I) (α : I → Type) [∀ i, Fintype (α i)] (C : I → Slot) : Prop where
  km : Known s (fun i => (C i).m)
  ks : Known s (fun i => (C i).s)
  ke : Known s (fun i => (C i).e)
  theta : Known s (fun i => (C i).θ)
  tm : Small s (fun i => (C i).m)
  ts : Small s (fun i => (C i).s)
  te : Small s (fun i => (C i).e)
  pow : Small s (fun i => 2^(C i).e)
  bound : ChoiceBound s α (fun i => 4*(C i).m)

omit [∀ i, Codec (α i)] in
theorem SlotClock.pull (c : SlotClock s α C) (d : Refines t s f) :
    SlotClock t (fun j => α (f j)) (fun j => C (f j)) :=
  ⟨c.km.pull d,c.ks.pull d,c.ke.pull d,c.theta.pull d,
    c.tm.pull d,c.ts.pull d,c.te.pull d,c.pow.pull d,c.bound.pull d⟩

omit [∀ i, Codec (α i)] in
theorem SlotClock.tol (c : SlotClock s α C) : Known s (fun i => (C i).tol) :=
  (Known.one _).div (c.ke.pow2 c.te)

structure PlanClock (s : World I) (α : I → Type) [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
    (P : I → Plan) : Prop where
  slot : SlotClock s α (fun i => (P i).cfg)
  M : Known s (fun i => (P i).M)
  time : Small s (fun i => (P i).M)
  rho : Known s (fun i => (P i).ρ)
  q : Known s (fun i => (P i).q)
  codes : AllCodes s α (fun i => (P i).cfg.m)

theorem PlanClock.pull (c : PlanClock s α P) (d : Refines t s f) :
    PlanClock t (fun j => α (f j)) (fun j => P (f j)) :=
  ⟨c.slot.pull d,c.M.pull d,c.time.pull d,c.rho.pull d,c.q.pull d,c.codes.pull d⟩

theorem Access.anchorQuery (g : Access s G) (b : Known s e) (k : Known s V) (l : Known s L)
    (x : Known s D) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α (fun i => 4*a i)) :
    Prepared s (fun i => Anchors.query (G i) (e i) (V i) (L i) (D i) (a i)) := by
  have B := x.subsets ((Known.nat s 4).nmul n) ((Small.const s 4).mul time) bound
  apply Prepared.send k b B
  intro J t u d y m _
  exact ((g.region l x).pull d).diff ((g.pull d).shadow (g.verts.pull d) m)

theorem Access.slot (g : Access s G) (c : SlotClock s α C) (b : Known s e)
    (k : Known s V) (x : Known s X) (p : Known s U) (l : Known s L)
    (h : Known s μ) (z : Known s ν) :
    Prepared s (fun i => (C i).run (G i) (e i) (V i) (X i) (U i) (L i) (μ i) (ν i)) := by
  have H := g.heavy (C:=C) c.theta x p z
  have D := g.greedy h H p c.ks c.ts
  have T := x.diff H
  unfold Slot.run
  dsimp only
  apply (g.anchorQuery b k l D c.km c.tm c.bound).bind
  intro J t f d y m _
  have K := c.pull d
  apply ((g.pull d).highQuery (b.pull d) m.snd.fst (h.pull d) (T.pull d) K.tol
    K.ke K.te K.pow).bind
  intro W w u a v n _
  have E := a.trans d
  have R := (g.pull E).cover (h.pull E) (T.pull E) (c.tol.pull E) n.snd.snd
  exact Prepared.done n.snd.fst (((g.cold h T c.tol).pull E).pair ((m.snd.snd.pull a).union R))

end Lemmata.PerfectComm.StabGen.Time
