module

public import Lemmata.PerfectComm.Paper.Time.Index
public import Lemmata.PerfectComm.Paper.Det.Charge

@[expose] public section

/-! Enumerating tagged tests and maintaining the single history used by both players. -/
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

variable {H : ∀ i, Det.History (α i) (m i)} {x : ∀ i, α i}

omit [∀ i, Fintype (α i)] in
theorem Known.owner (k : Known s l) (y : Known s x) :
    Known s (fun i => Det.owner (l i) (x i)) :=
  ((Known.nat s 0).nlt ((Known.bool s true).hits y k)).toBool

omit [∀ i, Fintype (α i)] in
theorem Known.zone (k : Known s l) (v : Known s Y) (b : Known s e) :
    Known s (fun i => Det.zone (l i) (Y i) (e i)) := by
  unfold Det.zone
  apply v.filter
  intro J t u d y n _
  exact (Known.nat t 0).nlt ((b.pull d).hits n (k.pull d))

omit [∀ i, Fintype (α i)] in
theorem Known.recordCenters (h : Known s H) (n : Known s a) (v : Known s V) :
    Known s (fun i => Det.extend (H i) (a i) (V i)) := by
  apply h.domain.tabulate
  intro J t u d j b
  exact Known.ite (b.finVal.eq (n.pull d)) (v.pull d) ((h.pull d).lookup b)

theorem Access.blockedColors (g : Access s G) (h : Known s H) (M : Known s m)
    (k : Known s a) (time : Small s a) (le : ∀ i, a i ≤ 2*m i) (u : Known s x) :
    Known s (fun i => Det.blocked (G i) (H i) (a i) (x i)) := by
  unfold Det.blocked
  apply (k.rangeSet time).filter
  intro J t f d j n hj
  have lt (i) := (mem_range.mp (hj i)).trans_le (le _)
  have K : Known t (fun i => Det.entry (H (f i)) (j i)) :=
    ((h.pull d).lookup (n.fin lt)).congr (fun i => by simp [Det.entry, lt i])
  have F := (g.pull d).color (n.nlt (M.pull d)).toBool
  apply K.any
  intro K w v b y yk _
  exact (F.pull b).adj yk (u.pull (b.trans d))

theorem Access.balance (g : Access s G) (h : Known s H) (M : Known s m)
    (k : Known s a) (time : Small s a) (le : ∀ i, a i ≤ 2*m i)
    (p : Known s μ) (q : Known s r) (l : Known s R) :
    Known s (fun i => Det.weights (G i) (μ i) (r i) (R i) (H i) (a i)) := by
  apply g.verts.tabulate
  intro J t f d x n
  have B := (g.pull d).blockedColors (h.pull d) (M.pull d) (k.pull d)
    (time.pull d) (fun _ => le _) n
  have C := ((l.pull d).lookup n).diff (B.inter ((k.rangeSet time).pull d))
  exact ((p.pull d).lookup n).mul ((q.pull d).powVar C.card C.short.card)

theorem Access.phi (g : Access s G) (v : Known s V) (z : Known s l)
    (M : Known s m) (time : Small s m) (q : Known s r) (h : Known s H) :
    Known s (fun i => Det.phi (G i) (V i) (l i) (r i) (H i)) := by
  have n := (Known.nat s 2).nmul M
  have tn := (Small.const s 2).mul time
  apply g.verts.tabulate
  intro J t f d x u
  have F := (z.pull d).owner u
  have K := (n.rangeSet tn).pull d
  have colors : Known t (fun i => Det.colors (m (f i)) (Det.owner (l (f i)) (x i)) (2*m (f i))) := by
    unfold Det.colors
    apply K.filter
    intro K w v b j y _
    exact (y.nlt (M.pull (b.trans d))).toBool.eq (F.pull b)
  have B := (g.pull d).blockedColors (h.pull d) (M.pull d) (n.pull d)
    (tn.pull d) (fun _ => le_rfl) u
  have C := colors.diff B
  have P := (F.hits u (z.pull d)).half.nmin C.card
  have W := ((g.verts.constant (Known.one _)).mask v).pull d
  exact (W.lookup u).mul ((q.pull d).powVar P (C.short.card.mono (fun _ => min_le_right ..)))

def JointCodes (s : World I) (α : I → Type) [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
    (m : I → ℕ) : Prop :=
  Known s (fun i => (univ : Finset (Det.Code (α i) (m i))))

theorem JointCodes.pull (h : JointCodes s α m) (d : Refines t s f) :
    JointCodes t (fun j => α (f j)) (fun j => m (f j)) :=
  Known.pull (u:=fun i => (univ : Finset (Det.Code (α i) (m i)))) h d

theorem JointCodes.of_bound (v : Known s (fun i => (univ : Finset (α i)))) (n : Known s m)
    (time : Small s m) (bound : ChoiceBound s α (fun i => 4*m i+10))
    (size : Small s (fun i =>
      (2*m i * (Fintype.card (α i)+1)^(4*m i+10)+1)^(2*m i))) : JointCodes s α m := by
  have K := ((Known.nat s 4).nmul n).nadd (Known.nat s 10)
  have B := ((Small.const s 4).mul time).add (Small.const s 10)
  exact all_codes_aux v ((Known.nat s 2).nmul n) ((Small.const s 2).mul time) K B bound size

theorem Access.jointTests (g : Access s G) (all : JointCodes s α m)
    (M : Known s m) (time : Small s m) (q : Known s r) (v : Known s V) (z : Known s l) :
    Known s (fun i => Det.tests (G i) (V i) (l i) (r i) (m i)) := by
  unfold JointCodes at all
  apply all.tabulate
  intro J t f d c u
  exact (g.pull d).phi (v.pull d) (z.pull d) (M.pull d) (time.pull d) (q.pull d)
    (u.domain.tabulate (fun i j => (c i j).val) (fun {_ _ _} b {_} n => ((u.pull b).lookup n).val))

end Lemmata.PerfectComm.StabGen.Time
