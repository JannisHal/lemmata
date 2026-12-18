module

public import Lemmata.PerfectComm.Deterministic.Time.Sweep
public import Lemmata.PerfectComm.Deterministic.Both

@[expose] public section

/-! End-to-end generation of the two ordered orientations of a merge. -/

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

open Lemmata.PerfectComm.Multi (demand)

def sweepLog {A : Type} [Fintype A] [Codec A] (c : Slot) (G : SimpleGraph A)
    (b : Bool) (V X : Finset A) (L : Finset (Finset A)) (μ ν : A → ℝ)
    (q : ℝ) (R : A → Finset ℕ) :=
  (Sweep.run c G b V X L μ ν q R c.m).bind fun U v => Tree.done U v.1

theorem Access.sweepLog (g : Access s G) (c : SlotClock s α C) (b : Known s e)
    (v : Known s V) (x : Known s X) (l : Known s L) (h : Known s μ) (p : Known s ν)
    (q : Known s r) (k : Known s R)
    (few : Few s (fun i => Time.sweepLog (C i) (G i) (e i) (V i) (X i) (L i)
      (μ i) (ν i) (r i) (R i))) :
    Prepared s (fun i => Time.sweepLog (C i) (G i) (e i) (V i) (X i) (L i)
      (μ i) (ν i) (r i) (R i)) := by
  let S := fun i => Time.sweep (C i) (G i) (e i) (V i) (X i) (L i) (μ i) (ν i)
    (r i) (R i) (C i).m
  have eq (i : I) : (S i).bind (fun W t => Tree.done W t.1) =
      Time.sweepLog (C i) (G i) (e i) (V i) (X i) (L i) (μ i) (ν i) (r i) (R i) :=
    sweep_out ..
  apply Prepared.congr _ eq
  apply (g.sweep c b v x l h p q k (few.congr (fun i => (eq i).symm)).before).bind
  intro J t f d y m _
  exact Prepared.done m.snd.fst m.snd.snd.fst

variable [∀ i, Nonempty (α i)]

theorem Access.orientation (g : Access s G) (c : PlanClock s α P) (b : Known s e)
    (v : Known s V) (k : Known s l) (h : Known s μ) (p : Known s ν)
    (few : Few s (fun i => (P i).run (G i) (e i) (V i) (l i) (μ i) (ν i))) :
    Prepared s (fun i => (P i).run (G i) (e i) (V i) (l i) (μ i) (ν i)) := by
  have F := g.color b
  have n := c.slot.km
  have time := c.slot.tm
  have D := g.verts.demand b k
  have Z := p.mask v
  have H := F.testClass c.codes n time c.q Z D
  have B := g.avoid k
  have S := h.points B H c.rho c.M c.time
  have Y := h.measure B H c.rho c.M c.time
  have X := g.verts.requests k b S
  have R := F.assigned n time (c.slot.bound.mono (fun _ => by omega)) X
  exact g.sweepLog c.slot b v (D.active v) (k.lane b) h (Y.weight Z) c.q R few

theorem Access.both (g : Access s G) (c : PlanClock s α P)
    (v : Known s V) (h : Known s μ) (k : Known s l)
    (few : Few s (fun i => (P i).both (G i) (V i) (μ i) (l i))) :
    Prepared s (fun i => (P i).both (G i) (V i) (μ i) (l i)) := by
  unfold Plan.both at *
  apply Prepared.build few
  · exact g.orientation c (Known.bool _ true) v k h
      (g.verts.powerDemand c.q (Known.bool _ false) k)
  · intro J t f d x m _ size
    have H := (g.verts.pull d).powerHits (c.q.pull d) (Known.bool _ true) m.snd.snd
    apply ((g.pull d).orientation (c.pull d) (Known.bool _ false) m.snd.fst (k.pull d)
      (h.pull d) H size.before).bind
    intro K w u e y n _
    exact Prepared.done n.snd.fst ((m.snd.snd.pull e).append n.snd.snd)

variable {A : Type} [Fintype A] [Codec A] [Nonempty A] {x : List ℕ × Tree.Leaf A (Logbook A)}

theorem orientation_length (p : Plan) (G : SimpleGraph A) (f : Bool) (V : Finset A)
    (l : Logbook A) (μ t : A → ℝ) (h : x ∈ (p.run G f V l μ t).tips) :
    x.2.2.length = p.cfg.m := by
  unfold Plan.run at h
  obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind h
  rw [Tree.tips,mem_singleton] at hw
  rw [hw]
  exact run_length _ _ _ _ _ _ _ _ _ _ _ he

theorem both_length (p : Plan) (G : SimpleGraph A) (V : Finset A) (μ : A → ℝ)
    (l : Logbook A) (h : x ∈ (p.both G V μ l).tips) :
    x.2.2.length = 2*p.cfg.m := by
  unfold Plan.both at h
  obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind h
  obtain ⟨u,hu,v,hv,rfl⟩ := Tree.tip_bind hw
  rw [Tree.tips,mem_singleton] at hv
  rw [hv]
  change (e.2.2 ++ u.2.2).length = _
  rw [List.length_append,orientation_length _ _ _ _ _ _ _ he,orientation_length _ _ _ _ _ _ _ hu,
    two_mul]

end Lemmata.PerfectComm.StabGen.Time
