module

public import Lemmata.PerfectComm.Deterministic.Sharp.Halve
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The two moves together halve a power-of-two bound on the active
order. Charging the current length gives L(L+5) bits in total. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp.Halve
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (digits Perfect)

variable {α : Type} {G F : SimpleGraph α} {U V X Y D S : Finset α} {x : α}
    {f : Bool} {n L i k : ℕ}
variable [Labels α]

def round (G : SimpleGraph α) (V : Finset α) (_ : Unit) : Tree α Unit :=
  (move G true V (low G V)).bind fun U _ => move G false U U

theorem round_ok (G : SimpleGraph α) (size : V.card ≤ 2^(i+1)) :
    Checked G V (2*(i+3)) (round G V ()) (fun U _ => U.card ≤ 2^i) := by
  have pos : 1 ≤ (2:ℕ)^i := Nat.one_le_pow _ _ (by decide)
  have first := move_ok G true (show low G V ⊆ V from filter_subset ..) size pos (by
    intro x hx
    change (nbr G V x).card ≤ 2^i
    rw [pow_succ] at size
    have le : 2*(nbr G V x).card ≤ V.card := (mem_filter.mp hx).2
    omega)
  apply first.thenDo (n:=i+1+2) (by omega)
  intro U sub _ side
  have small := (card_le_card sub).trans size
  have good (x) (hx : x ∈ U) : (nbr (color G false) U x).card ≤ 2^i := by
    rcases side with yes | no
    · change (nbr Gᶜ U x).card ≤ 2^i
      have hh := high (yes hx) sub
      rw [pow_succ] at size
      omega
    · exact (card_le_card (nbr_sub ..)).trans no
  apply (move_ok G false le_rfl small pos good).mono le_rfl
  rintro X _ _ (none|done)
  · rw [sdiff_self] at none
    exact (card_le_card none).trans (by simp)
  · exact done

def walk (G : SimpleGraph α) : ℕ → Finset α → Tree α Unit
  | 0 => fun V => .done V ()
  | i+1 => fun V => (round G V ()).bind fun U _ => walk G i U

theorem succ (G : SimpleGraph α) (i : ℕ) (V : Finset α) :
    walk G (i+1) V = (walk G i V).bind (round G) := by
  induction i generalizing V with
  | zero =>
    change (round G V ()).bind Tree.done = _
    rw [Tree.bind_done]
    rfl
  | succ i ih =>
    change (round G V ()).bind (fun U _ => walk G (i+1) U) =
      ((round G V ()).bind (fun U _ => walk G i U)).bind (round G)
    rw [Tree.bind_assoc]
    exact congrArg (round G V ()).bind (funext fun U => funext fun _ => ih U)

theorem walk_ok (G : SimpleGraph α) (size : V.card ≤ 2^i) :
    Checked G V (i*(i+5)) (walk G i V) (Finish.End G) := by
  induction i generalizing V with
  | zero =>
    rw [walk]
    apply Checked.done
    intro x hx y hy ne
    exact False.elim (ne (card_le_one.mp size x hx y hy))
  | succ i ih =>
    rw [walk]
    exact (round_ok G size).thenDo (n:=i*(i+5)) (by exact le_of_eq (by ring))
      (fun _ _ _ small => ih small)

theorem ratio (pos : 1 ≤ n) (le : n ≤ 27) : 2^n+5 ≤ 241000*n^2 := by
  interval_cases n <;> decide

variable [Fintype α]

def generate (G : SimpleGraph α) := walk G (digits (Fintype.card α)) univ

theorem checked (G : SimpleGraph α) (small : digits (digits (Fintype.card α)) ≤ 27) :
    Checked G univ (241000 * rowscale (Fintype.card α)) (generate G) (Finish.End G) := by
  let L := digits (Fintype.card α)
  have order : (univ : Finset α).card ≤ 2^L := by rw [card_univ]; exact (below _).le
  apply (walk_ok G order).pad
  have le : L+5 ≤ 241000 * (digits L)^2 :=
    (Nat.add_le_add_right (below L).le 5).trans (ratio (digits_pos L) small)
  exact (Nat.mul_le_mul_left L le).trans_eq (by unfold rowscale L; ring)

end Lemmata.PerfectComm.StabGen.Sharp.Halve
