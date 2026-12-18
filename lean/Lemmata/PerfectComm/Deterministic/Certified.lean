module

public import Lemmata.PerfectComm.Deterministic.Counts

@[expose] public section

/-! Functional correctness and size of the uniform public construction.
The cost of constructing the rows is accounted for separately. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm
open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

variable {α : Type} [Fintype α] [Labels α] [Nonempty α]
  {G : SimpleGraph α} {H d₀ : ℕ}

def formulation (d₀ H : ℕ) (G : SimpleGraph α) : LP.System α :=
  LP.compile (generate d₀ H G)

structure Exact (G : SimpleGraph α) (Q : LP.System α) (b : ℕ) : Prop where
  extension : IsExtension (stabPolytope G) (zeroLocus (LP.equalities Q)) (LP.slacks Q) (LP.readout Q)
  projected : LP.projection Q = stabPolytope G
  inequalities : (LP.inequalities Q).card ≤ 2^b
  constraints : Q.card+1 ≤ 2^(2*b)
  columnBound : (LP.columns Q).card ≤ 2^(2*b)

theorem certified (deep : Base.Deep d₀) (wide : Base.Wide d₀ H) (pg : Perfect G) :
    Exact G (formulation d₀ H G) ((bitConst H + 1) * rowscale (Fintype.card α)) := by
  let n := Fintype.card α
  let B := rowscale n
  let c := bitConst H * B
  let T := generate d₀ H G
  have check := generate_checked deep wide pg
  obtain ⟨_,_,leaves,nodes⟩ := check.size
  have pos := digits_pos n
  have log : digits n ≤ B := Nat.le_mul_of_pos_right _ (pow_pos (digits_pos _) 2)
  have size : n+1 ≤ 2^B := (below n).trans_le (Nat.pow_le_pow_right (by decide) log)
  have var : T.nodes * (n+1) ≤ 2^c*2^c*2^B := by
    apply Nat.mul_le_mul _ size
    exact nodes.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=c)))
  have eq : (bitConst H+1)*rowscale (Fintype.card α) = c+B := by unfold c B n; ring
  rw [eq]
  refine ⟨LP.exact_extension pg check,LP.exact_projection pg check,?_,?_,?_⟩
  · rw [pow_add]
    exact (LP.le_count T).trans (Nat.mul_le_mul leaves size)
  · apply (Nat.add_le_add_left (by omega : 1 ≤ n+1) _).trans
    apply (LP.size T).trans
    have bd := Nat.mul_le_mul_left 2 var
    rw [← pow_add,← pow_add,← pow_succ'] at bd
    rw [show 2*(n+1)*T.nodes = 2*(T.nodes*(n+1)) by ring]
    exact bd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · apply (LP.columns_size T).trans
    rw [← pow_add,← pow_add] at var
    exact var.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem uniform :
    ∃ H, ∀ {α : Type} [Fintype α] [Labels α] [Nonempty α] (G : SimpleGraph α), Perfect G →
      Exact G (formulation 12 H G) ((bitConst H+1) * rowscale (Fintype.card α)) := by
  obtain ⟨H,d,w⟩ := constants
  exact ⟨H,fun G pg => certified d w pg⟩

end Lemmata.PerfectComm.StabGen
