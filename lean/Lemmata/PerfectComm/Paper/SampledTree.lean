module

public import Lemmata.PerfectComm.Paper.Main
public import Lemmata.PerfectComm.Paper.Det.Tree

@[expose] public section

/-! Apply the sparse linear-system compiler to the original reassignment
protocol. The strict bit estimate pays for the normalization, all link
equations and every column within the exponent of Theorem 6.2. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Sample
open Finset Classical StabGen
open Lemmata.PerfectComm (Perfect digits)
open Paper.Det (Final)
variable {α : Type} [Fintype α] [StabGen.Labels α] {G : SimpleGraph α}
  {L J d u : ℕ}

def tree (G : SimpleGraph α) (J d u : ℕ) :=
  (Schedule.build G u d univ Finish.white).bind (Final.finishBoth G J)

theorem tree_ok (pg : Perfect G) (h : Schedule.Profile L J d u) (pl : 0 < L)
    (cap : Fintype.card α < 2^L) :
    Checked G univ ((241*1024)*L*J^2) (tree G J d u) (Finish.End G) := by
  apply Checked.pad _ h.bits_tight
  apply (Schedule.build_ok pg h le_rfl univ Finish.white Finish.white_nn).bind
  exact fun _ _ _ out => Final.finishBoth_ok pg h pl (by rwa [card_univ]) out


def generate (G : SimpleGraph α) :=
  let L := digits (Fintype.card α)
  let J := digits L
  let d := Schedule.depth L J
  if 28 ≤ J then tree G J d (Schedule.start L d) else Sharp.Halve.generate G

theorem checked (pg : Perfect G) :
    Checked G univ ((241*1024)*rowscale (Fintype.card α)) (generate G) (Finish.End G) := by
  unfold generate
  dsimp only
  split
  next big =>
    rw [rowscale,← mul_assoc]
    exact tree_ok pg (Schedule.profile (Schedule.digits_ge_one _) big)
      (Schedule.digits_ge_one _) (Schedule.digits_bound _)
  next small =>
    exact (Sharp.Halve.checked G (by omega)).pad (Nat.mul_le_mul_right _ (by decide))

/-- The compiler uses a public choice of successful lists at each merge.
Every child of every message node is included, even on unreachable paths. -/
theorem exact_lp (pg : Perfect G) :
    (let b := communicationBits (Fintype.card α)
     let Q := LP.compile (generate G)
     Exact G Q b ∧ Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b) := by
  rw [communicationBits,Nat.mul_assoc]
  exact Sharp.precise_of_checked (k:=18) pg (checked pg) (by decide) (by decide)

end Lemmata.PerfectComm.Paper.Sample
