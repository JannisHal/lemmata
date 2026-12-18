module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Lemmata.PerfectComm.Paper.Time.Run
public import Lemmata.PerfectComm.Paper.Det.Build
public import Lemmata.PerfectComm.Deterministic.Time.Limits
public import Lemmata.PerfectComm.Deterministic.Time.Control

@[expose] public section

/-! Uniform computation of the depth, initial progress, and parameters at any level. -/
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

open Lemmata.PerfectComm (digits Perfect)
open Paper.Schedule (progress Profile)
variable {u d j : I → ℕ}

theorem Known.ndiv (p : Known s a) (q : Known s b) : Known s (fun i => a i / b i) :=
  (p.cast.div q.cast).floor.congr (fun _ => Nat.floor_div_eq_div ..)

theorem Known.clog (p : Known s a) : Known s (fun i => Nat.clog 2 (a i)) := by
  apply (Known.ite ((Known.nat s 1).nlt p) ((p.nsub (Known.nat _ 1)).digits) (Known.nat _ 0)).congr
  intro i
  split
  next h =>
    apply Nat.le_antisymm
    · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
        (lt_of_le_of_lt (Nat.pow_log_le_self _ (by omega : a i - 1 ≠ 0)) (by omega))
    · exact Nat.clog_le_of_le_pow (by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a i - 1)
        omega)
  next h => exact (Nat.clog_of_right_le_one (by omega) _).symm

theorem Known.width (p : Known s u) : Known s (fun i => Paper.width (u i)) :=
  ((Known.nat s 1024).nmul p).clog

abbrev length (α : Type) [Fintype α] := digits (Fintype.card α)
abbrev logLength (α : Type) [Fintype α] := digits (length α)

def initial (L : ℕ) := Schedule.start L (Schedule.depth L (digits L))

structure Chart (s : World I) (α : I → Type) [∀ i, Fintype (α i)] (d u : I → ℕ) : Prop where
  scale : ∀ i, s.scale i = rowscale (Fintype.card (α i))
  profile : ∀ i, Profile (length (α i)) (logLength (α i)) (d i) (u i)
  kd : Known s d
  ku : Known s u

omit [∀ i, Codec (α i)] in
theorem Chart.pull (h : Chart s α d u) (r : Refines t s f) :
    Chart t (fun j => α (f j)) (fun j => d (f j)) (fun j => u (f j)) :=
  ⟨fun _ => (r.scale _).trans (h.scale _),fun _ => h.profile _,h.kd.pull r,h.ku.pull r⟩

theorem chart (v : Known s (fun i => (univ : Finset (α i))))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i)))
    (big : ∀ i, 28 ≤ logLength (α i)) :
    Chart s α (fun i => Schedule.depth (length (α i)) (logLength (α i)))
      (fun i => initial (length (α i))) := by
  have P (i) := Schedule.profile (Schedule.digits_ge_one _) (big i)
  have L := v.fcard.digits
  have J := L.digits
  have D := ((((Known.nat s 4).nmul L).ndiv J).digits).nsub (Known.nat s 1)
  simp only [Nat.add_sub_cancel] at D
  have T := D.npow2 ((Small.scale s).mono fun i =>
    (show Schedule.depth (length (α i)) (logLength (α i)) ≤ length (α i) from
      ((Nat.le_add_right _ _).trans (P i).dhi).trans (Det.large_L (P i))).trans
        ((length_le _).trans_eq (eq i).symm))
  have two := Known.nat s 2
  exact ⟨eq,P,D,(((two.nmul L).nadd ((D.nadd two).nmul T)).nadd
    ((two.nmul T).nsub (Known.nat s 1))).ndiv (two.nmul T)⟩

omit [∀ i, Codec (α i)] in
theorem Chart.length_bound (h : Chart s α d u) (i : I) : length (α i) ≤ s.scale i :=
  (length_le _).trans_eq (h.scale i).symm

omit [∀ i, Codec (α i)] in
theorem Chart.log_bound (h : Chart s α d u) (i : I) : logLength (α i) ≤ s.scale i :=
  (Det.large_L (h.profile i)).trans (h.length_bound i)

omit [∀ i, Codec (α i)] in
theorem Chart.td (h : Chart s α d u) : Small s d :=
  (Small.scale s).mono (fun i => le_trans (by have := (h.profile i).dhi; omega) (h.log_bound i))

omit [∀ i, Codec (α i)] in
theorem Chart.tu (h : Chart s α d u) : Small s u :=
  (Small.scale s).mono (fun i => (h.profile i).u_high.trans (h.log_bound i))

omit [∀ i, Codec (α i)] in
theorem Chart.progress (h : Chart s α d u) (n : Known s j) (le : ∀ i, j i ≤ d i) :
    Known s (fun i => Schedule.progress (u i) (j i)) := by
  have p := n.npow2 (h.td.mono le)
  have two := Known.nat s 2
  apply (((((two.nmul h.ku).nmul p).nadd two).nsub ((n.nadd two).nmul p)).half).congr
  intro i
  have := (h.profile i).exact_step (le i)
  omega

end Lemmata.PerfectComm.StabGen.Time
