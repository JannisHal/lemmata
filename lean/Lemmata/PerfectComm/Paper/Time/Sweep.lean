module

public import Lemmata.PerfectComm.Paper.Time.History
public import Lemmata.PerfectComm.Deterministic.Time.Sweep

@[expose] public section

/-! Generate all messages and outputs for successive partial sweeps. -/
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

section
variable {A : Type} [Fintype A] [Codec A] (c : Slot) (F : SimpleGraph A)
  (V Y : Finset A) (l : Logbook A) (μ ν : A → ℝ) (q : ℝ) (R : A → Finset ℕ)

theorem joint_mono : Monotone fun k => (Det.sweep c F V Y l μ ν q R k).nodes := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Det.sweep.eq_2]
  exact Tree.nodes_le_bind ..

theorem joint_length (k : ℕ) {x : List ℕ × Tree.Leaf A (Det.State A c.m)}
    (hx : x ∈ (Det.sweep c F V Y l μ ν q R k).tips) : x.2.2.1.length = k := by
  induction k generalizing x with
  | zero =>
    rw [Det.sweep,Tree.tips,mem_singleton] at hx
    rw [hx]; rfl
  | succ k ih =>
    rw [Det.sweep] at hx
    obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind hx
    obtain ⟨u,_,v,hv,rfl⟩ := Tree.tip_bind hw
    rw [Tree.tips,mem_singleton] at hv
    rw [hv]
    exact congrArg Nat.succ (ih he)
end

theorem Access.jointSweep (g : Access s G) (c : RootClock s α C)
    (v : Known s V) (x : Known s Y) (z : Known s l) (h : Known s μ) (p : Known s ν)
    (b : Known s q) (k : Known s R)
    (few : Few s (fun i => Det.sweep (C i) (G i) (V i) (Y i) (l i) (μ i) (ν i)
      (q i) (R i) (2*(C i).m))) :
    Prepared s (fun i => Det.sweep (C i) (G i) (V i) (Y i) (l i) (μ i) (ν i)
      (q i) (R i) (2*(C i).m)) := by
  have n := (Known.nat s 2).nmul c.km
  have tn := (Small.const s 2).mul c.tm
  have U := n.univFin tn
  obtain ⟨d,hd⟩ := g.verts.short
  obtain ⟨e',he⟩ := U.short
  have B := Small.budget s d
  have one := Small.const s 1
  have M := U.bound.mul ((((Small.budget s e').add (B.mul (B.add one))).add one).add one)
  have size := ((tn.logWidth B).add M).add one
  let S := fun i => Det.sweep (C i) (G i) (V i) (Y i) (l i) (μ i) (ν i) (q i) (R i)
  apply Prepared.iterate g.verts S n tn few (fun _ => joint_mono ..) size
  · intro i j hj u hu
    have le := (joint_length _ _ _ _ _ _ _ _ _ _ hu).le.trans hj.le
    exact Size.pair (Size.log (hd i) le) (Size.funBound (he i) (fun _ => Size.univ (hd i) _))
  · exact Prepared.done v ((Known.nil _ _).pair (U.constant (Known.empty s α)))
  · intro J t f u j n' lt prev _
    unfold S
    simp only [Det.sweep.eq_2]
    apply prev.bind
    intro K w i d y m _
    have E := d.trans u
    have M := c.km.pull E
    have a := n'.pull d
    have F := (a.nlt M).toBool
    have H := m.snd.snd.snd
    have W := (g.pull E).balance H M a ((tn.pull E).mono (fun _ => (lt _).le))
      (fun _ => (lt _).le) (p.pull E) (b.pull E) (k.pull E)
    apply (((g.pull E).color F).rootedSlot (c.pull E) F m.snd.fst
      ((z.pull E).zone (x.pull E) F) ((k.pull E).members a) ((z.pull E).lane F) (h.pull E) W).bind
    intro D t' r e y' m' _
    exact Prepared.done m'.snd.fst
      ((((F.pull e).pair m'.snd.snd.fst).cons (m.snd.snd.fst.pull e)).pair
        ((H.pull e).recordCenters (a.pull e) m'.snd.snd.snd))

end Lemmata.PerfectComm.StabGen.Time
