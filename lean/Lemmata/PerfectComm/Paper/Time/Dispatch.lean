module

public import Lemmata.PerfectComm.Paper.Time.Space
public import Lemmata.PerfectComm.Paper.Time.Base
public import Lemmata.PerfectComm.Deterministic.Time.Dispatch

@[expose] public section

/-! Computing any one instruction uniformly over all the current leaves. -/
noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm.Iterated hiding width
open Paper

variable {I J : Type} {s : World I} {t : World J} {f : J → I}
  {a b k n m : I → ℕ} {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
  {G : ∀ i, SimpleGraph (α i)} {U V X Y D : ∀ i, Finset (α i)}
  {L : ∀ i, Finset (Finset (α i))} {μ ν : ∀ i, α i → ℝ} {r q : I → ℝ}
  {e : I → Bool} {l : ∀ i, Logbook (α i)} {R : ∀ i, α i → Finset ℕ}
  {C : I → Slot} {P : I → Plan}

open Lemmata.PerfectComm (digits Perfect)
open Paper.Schedule (progress Profile)
variable {u d j : I → ℕ}
open Paper (width sparsity)
variable {Z : ∀ i, Call.State (α i)} {p : ∀ i, Call.Frame (α i)} {c : I → Command}
  {o : ∀ i, Call.Answer (α i)}

omit [∀ i, Fintype (α i)] in
theorem Known.noReport (s : World I) (α : I → Type) [∀ i, Codec (α i)] :
    Known s (fun i => Call.empty (α i)) :=
  (Known.empty s α).pair (Known.nil s _)

theorem Known.frame (z : Known s Z) : Known s (fun i => Call.top (Z i)) :=
  z.snd.snd.headD ((Known.empty s α).pair (z.fst.pair (Known.noReport s α)))

theorem Known.callEnter (v : Known s V) (z : Known s Z) :
    Known s (fun i => Call.enter (V i) (Z i)) :=
  z.fst.pair ((Known.noReport s α).pair
    ((v.pair (z.fst.pair (Known.noReport s α))).cons z.snd.snd))

theorem Known.callMiddle (z : Known s Z) (h : Chart s α d u) (k : Known s j)
    (le : ∀ i, j i ≤ d i) : Known s (fun i => Call.middle (u i) (j i) (Z i)) := by
  have P := z.frame
  have W := P.snd.fst.fst
  have B := (h.progress k le).nadd (Known.nat s 2)
  have tb := (((Small.const s 4).mul (Small.scale s)).mono
    (fun i => (Det.progress_le (h.profile i) (le i)).trans
      (Nat.mul_le_mul_left _ (h.length_bound i)))).add (Small.const _ 2)
  have M := W.floored z.snd.fst.snd (k.npow2 (h.td.mono le)) (h.power le) B tb
  have D := Known.ite ((Known.zero _).lt (W.mass P.fst)) M W
  exact (D.pair (z.snd.fst.fst.union P.snd.fst.snd)).pair ((Known.noReport s α).pair
    ((P.fst.pair (P.snd.fst.pair z.snd.fst)).cons z.snd.snd.tail))

variable [∀ i, Nonempty (α i)]

theorem Access.amend (g : Access s G) (h : Chart s α d u) (k : Known s j)
    (lt : ∀ i, j i < d i) (v : Known s V) (w : Known s μ) (x : Known s X) (r : Known s o)
    (few : Few s (fun i => Call.amend (G i) (logLength (α i)) (u i) (j i)
      (V i) (μ i) (X i) (o i))) :
    Prepared s (fun i => Call.amend (G i) (logLength (α i)) (u i) (j i)
      (V i) (μ i) (X i) (o i)) := by
  have A := x.diff r.fst
  have M := A.mixed r.snd
  have Y := A.diff M
  have B := M.union r.fst
  have R := r.fst.union (A.pointsHeld r.snd)
  have P := h.plan g.verts k lt
  unfold Call.amend at *
  apply Prepared.split ((Known.zero _).lt (w.mass v)) few
  · intro J t f d n
    simp only [protect_eq] at n ⊢
    apply Prepared.build n
    · intro size
      exact Prepared.shielded (B.pull d) ((g.pull d).detRun (P.pull d) (Y.pull d)
        ((w.unitWeight v).pull d) ((Y.clipped r.snd).pull d) size.unshield)
    · intro K t' v e z m _ _
      have W := m.snd.fst.union (B.pull (e.trans d))
      have keep := R.pull (e.trans d)
      exact Prepared.done W (keep.pair ((W.diff keep).clipped m.snd.snd))
  · intro J t f d _
    exact Prepared.done (v.pull d) (Known.noReport _ _)

theorem Access.callCombine (g : Access s G) (h : Chart s α d u) (k : Known s j)
    (lt : ∀ i, j i < d i) (H : Known s p) (x : Known s V) (r : Known s o)
    (few : Few s (fun i => Call.combine (G i) (logLength (α i)) (u i) (j i) (p i) (V i) (o i))) :
    Prepared s (fun i => Call.combine (G i) (logLength (α i)) (u i) (j i) (p i) (V i) (o i)) :=
  g.amend h k lt H.fst H.snd.fst.fst (x.union H.snd.snd.fst)
    ((H.snd.snd.fst.union r.fst).pair (r.snd.append H.snd.snd.snd)) few

theorem Access.callDispatch (g : Access s G) (h : Chart s α d u)
    (k : Known s c) (inside : ∀ i, c i ∈ script (d i)) (v : Known s V) (z : Known s Z)
    (few : Few s (fun i => Call.dispatch (G i) (logLength (α i)) (u i) (c i) (V i) (Z i))) :
    Prepared s (fun i => Call.dispatch (G i) (logLength (α i)) (u i) (c i) (V i) (Z i)) := by
  unfold Call.dispatch at *
  apply Prepared.cond (k.fst.eq (Known.nat s 0))
  · intro J t f r yes
    apply Prepared.congr _ (fun j => (ite_eq_left (yes j)).symm)
    apply Prepared.build ((few.pull r).congr (fun j => ite_eq_left (yes j)))
    · intro size
      have l (i) := (h.profile i).u_high.trans (h.log_bound i)
      exact Prepared.shielded (z.fst.snd.pull r) ((g.pull r).paperBase (v.pull r) (z.fst.fst.pull r)
        (h.ku.pull r) (fun j => (l _).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans_eq
          (congrArg (3*·) (r.scale j).symm))) (fun j => ((h.profile _).b_high.trans
            (h.log_bound _)).trans_eq (r.scale j).symm) size.unshield)
    · intro K w u b x n _ _
      have E := b.trans r
      exact Prepared.done n.snd.fst ((z.fst.pull E).pair (n.snd.snd.pair (z.snd.snd.pull E)))
  · intro J t f r no
    have lt (i) := Call.command_lt (inside _) (no i)
    apply Prepared.congr _ (fun j => (ite_eq_right (no j)).symm)
    apply Prepared.split ((k.fst.pull r).eq (Known.nat _ 1))
      ((few.pull r).congr (fun j => ite_eq_right (no j)))
    · intro K w u b _
      exact Prepared.done (v.pull (b.trans r)) ((v.callEnter z).pull (b.trans r))
    · intro K w u b B
      have E := b.trans r
      apply Prepared.split ((k.fst.pull E).eq (Known.nat _ 2)) B
      · intro P p j M _
        have L := M.trans E
        have mid := (z.pull r).callMiddle (h.pull r) (k.snd.pull r) (fun i => (lt i).le)
        exact Prepared.done ((v.diff z.snd.fst.fst).pull L) (mid.pull (M.trans b))
      · intro P p j M B'
        have L := M.trans E
        apply Prepared.build B'
        · intro size
          exact Prepared.shielded (z.frame.snd.fst.snd.pull L)
            ((g.pull L).callCombine (h.pull L) (k.snd.pull L) (fun _ => lt _)
              (z.frame.pull L) (v.pull L) (z.snd.fst.pull L) size.unshield)
        · intro Q a i H x n _ _
          have U := H.trans L
          exact Prepared.done n.snd.fst
            ((z.frame.snd.fst.pull U).pair (n.snd.snd.pair (z.snd.snd.tail.pull U)))

end Lemmata.PerfectComm.StabGen.Time
