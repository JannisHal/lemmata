module

public import Lemmata.PerfectComm.Paper.Time.Sweep

@[expose] public section

/-! Construct the perfect-graph colorings on the sampled set, and the full refiner. -/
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

structure JointClock (s : World I) (α : I → Type) [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
    (P : I → Plan) : Prop where
  slot : RootClock s α (fun i => (P i).cfg)
  M : Known s (fun i => (P i).M)
  time : Small s (fun i => (P i).M)
  rho : Known s (fun i => (P i).ρ)
  q : Known s (fun i => (P i).q)
  codes : JointCodes s α (fun i => (P i).cfg.m)

theorem JointClock.pull (c : JointClock s α P) (d : Refines t s f) :
    JointClock t (fun j => α (f j)) (fun j => P (f j)) :=
  ⟨c.slot.pull d,c.M.pull d,c.time.pull d,c.rho.pull d,c.q.pull d,c.codes.pull d⟩

theorem Access.assign (g : Access s G) (c : RootClock s α C)
    (k : Known s l) (v : Known s V) :
    Known s (fun i => Det.assign (G i) (l i) (C i).m (V i)) := by
  apply g.verts.tabulate
  intro J t f d x y
  have b := (k.pull d).owner y
  have X := (g.verts.pull d).requests (k.pull d) b (v.pull d)
  have n := c.km.pull d
  have K := ((g.pull d).color b).assigned n (c.tm.pull d)
    ((c.bound.pull d).mono (fun _ => by omega)) X
  apply (K.lookup y).image
  intro D t' u e j r _
  exact Known.ite ((b.pull e).eq (Known.bool _ true)) r ((n.pull e).nadd r)

variable [∀ i, Nonempty (α i)]

theorem Access.prepare (g : Access s G) (c : JointClock s α P)
    (v : Known s Y) (k : Known s l) (h : Known s μ) :
    Known s (fun i => Det.prepare (P i) (G i) (Y i) (l i) (μ i)) := by
  have H := g.jointTests c.codes c.slot.km c.slot.tm c.q v k
  have B := g.avoid k
  have S := h.points B H c.rho c.M c.time
  exact (h.measure B H c.rho c.M c.time).pair (g.assign c.slot k S)

theorem Access.detRun (g : Access s G) (c : JointClock s α P)
    (v : Known s Y) (h : Known s μ) (k : Known s l)
    (few : Few s (fun i => Det.run (P i) (G i) (Y i) (μ i) (l i))) :
    Prepared s (fun i => Det.run (P i) (G i) (Y i) (μ i) (l i)) := by
  have D := g.prepare c v k h
  have W := D.fst.weight ((g.verts.constant (Known.one _)).mask v)
  unfold Det.run at *
  apply (g.jointSweep c.slot v v k h W c.q D.snd few.before).bind
  intro J t u d y n _
  exact Prepared.done n.snd.fst n.snd.snd.fst

end Lemmata.PerfectComm.StabGen.Time
