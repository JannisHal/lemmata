module

public import Lemmata.PerfectComm.Deterministic.Binary.Limits

@[expose] public section

/-! Every fixed rational program with a bounded work counter can be
simulated by a single bit-tree program on the same input family. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open StabGen.Time (Tape Bits Fits Prog Execution fee fee_ge maximumWork steps)
variable {A : I → Tape}

theorem Can.simulate (p : Prog) (h : Can s A)
    (time : Small s.base (fun i => (p.execute (A i)).2)) :
    Can s (fun i => (p.execute (A i)).1) := by
  induction p generalizing I with
  | atom o =>
    exact h.atom o time (fun _ => execute_fits (.atom o) _)
  | seq p q left right =>
    simp only [Prog.execute] at time ⊢
    apply right (left h (time.mono (fun _ => by omega)))
    exact time.mono (fun _ => by omega)
  | pair p q left right =>
    simp only [Prog.execute] at time ⊢
    have le (i : I) := fee_ge ((p.execute (A i)).2+(q.execute (A i)).2)
    exact (left h (time.mono (fun i => by have := le i; omega))).pairTape
      (right h (time.mono (fun i => by have := le i; omega)))
  | cond p q u first yes no =>
    simp only [Prog.execute] at time ⊢
    have test := first h (time.mono (fun _ => by omega))
    apply (test.lexEq (fixed _ (Tape.bool true))).branch
    · intro J t f r e
      apply Can.congr (yes (h.pull r) _)
      · intro j
        rw [ite_eq_left (e j)]
      · apply (time.reindex r.scale).mono
        intro j
        rw [ite_eq_left (e j)]
        omega
    · intro J t f r e
      apply Can.congr (no (h.pull r) _)
      · intro j
        rw [ite_eq_right (e j)]
      · apply (time.reindex r.scale).mono
        intro j
        rw [ite_eq_right (e j)]
        omega
  | each p ih =>
    let F (i : I) (y : Tape) := p.execute (Tape.pair (A i).left y)
    let L (i : I) := (A i).right.parse.map (F i)
    have small : Small s.base (fun i => maximumWork (L i)) :=
      time.mono (fun i => (Nat.le_add_left _ (A i).width).trans
        ((Nat.le_add_right ..).trans (fee_ge _)))
    simp only [Prog.execute,List.map_map,Function.comp_def]
    apply Can.frame
    apply h.right.parse.map
    intro J t f r y k mem
    apply ih ((h.left.pull r).pairTape k)
    apply (small.reindex r.scale).mono
    intro j
    exact maximum_ge (List.mem_map_of_mem (f:=F (f j)) (mem j))
  | loop p ih =>
    let E := fun i => (A i).left
    let x := fun i => (A i).right.right
    let n := fun i => ⌊(A i).right.left.head⌋₊
    let R := fun i => steps p.execute (E i) (x i)
    let cost := fun i => (A i).width+(R i (n i)).2+n i
    have total : Small s.base cost := time.mono
      (fun i => (Nat.le_add_right ..).trans (fee_ge (cost i)))
    have clock : Small s.base n := total.mono (fun _ => Nat.le_add_left ..)
    have fuel := h.right.left.head.qfloor.unary clock
    have sizeBound := (Small.const _ 1).add ((total.add (Small.const _ 1)).mul (Small.const _ 4))
    have cap := (Small.const _ 1).add (total.mul
      ((((Small.const _ 3).mul sizeBound).add (Small.const _ 2)).add (Small.const _ 1)))
    apply fuel.times (fun i j => (R i j).1) h.right.right cap
    · intro i j le
      apply tape_size
      have u := right_fits (right_fits (Tape.fits_width (A i)))
      apply (state_fits (execute_fits p) u (E i) j).mono
      exact (Nat.add_le_add_left (prior_cost le) _).trans (Nat.le_add_right ..)
    · intro J t f r j le num prev
      apply ih ((h.left.pull r).pairTape (num.natural.natTape.pairTape prev))
      apply (total.reindex r.scale).mono
      intro u
      exact (step_cost (le u)).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

end Lemmata.PerfectComm.StabGen.Binary
