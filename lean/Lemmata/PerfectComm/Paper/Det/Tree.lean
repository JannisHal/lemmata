module

public import Lemmata.PerfectComm.Paper.Det.Lists
public import Lemmata.PerfectComm.Deterministic.Sharp.Exact

@[expose] public section

/-! The whole deterministic deletion tree. Running the reserve stage before the two lists of tests keeps its choices independent of the test replies. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det.Final
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)
open Lemmata.PerfectComm.Multi (slots slot_total)
variable {α : Type} {G F : SimpleGraph α} {l : Logbook α} {V U T B Z : Finset α}
  {m a t e r L J u d : ℕ} {f : Bool} {ρ : Report α}

open Schedule (Profile progress)
variable [Fintype α] [StabGen.Labels α]

def finishBoth (G : SimpleGraph α) (J : ℕ) (Z : Finset α) (ρ : Report α) : Tree α Unit :=
  let X := Z \ ρ.1
  protect X (Paper.Base.build G (3*J) ρ.1 Finish.white)
    fun U σ => (checks G ρ.2 (U ∪ X) ()).bind (checks G σ.2)

theorem finishBoth_ok (pg : Perfect G) (h : Profile L J d u) (pl : 0 < L)
    (cap : V.card < 2^L)
    (report : Paper.Valid G Finish.white V (listSize u) (2^d)
      (progress u d) (sparsity (progress u d) (Paper.width u))
      (Schedule.reserve (listSize u) d) Z ρ) :
    Checked G Z (2*listSize u*(L+2) +
      (initialCost (3*J) + 2*listSize (3*J)*(3*J+2))) (finishBoth G J Z ρ) (Finish.End G) := by
  let X := Z \ ρ.1
  have part : ρ.1 ∪ X = Z := union_sdiff_of_subset report.held
  have tl : L ≤ progress u d := Nat.le_of_succ_le h.enough
  have el : L ≤ sparsity (progress u d) (Paper.width u) := by unfold sparsity; omega
  have rl := report.size.trans_lt h.reserve_small
  have c := Paper.Base.base pg (3*J) ρ.1 Finish.white Finish.white_nn
  conv => arg 2; rw [← part]
  apply protect_ok c (c:=2*listSize u*(L+2)+2*listSize (3*J)*(3*J+2)) (by omega)
  intro U sub σ record
  have no : σ.1 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero record.size)
  apply (complete report pl cap tl el (U ∪ X)).bind
  intro W wv _ clear
  apply (complete record (by have := h.large; omega) rl le_rfl
    (by unfold sparsity; omega) W).mono le_rfl
  intro Y yw _ done
  rw [no,sdiff_empty] at done
  intro x hx y hy ne
  rcases mem_union.mp (wv (yw hx)) with xu | xx
  · exact (ne (done x hx xu y hy)).elim
  · exact (ne (clear x (yw hx) xx y (yw hy))).elim

variable [Nonempty α]

def large (G : SimpleGraph α) (J d u : ℕ) :=
  (Det.build G J u d univ Finish.white).bind (finishBoth G J)

theorem large_ok (pg : Perfect G) (h : Profile L J d u) (pl : 0 < L)
    (nl : Fintype.card α < 2^L) (lj : L < 2^J) :
    Checked G univ ((2^27+2^18)*L*J^2) (large G J d u) (Finish.End G) := by
  apply Checked.pad _ (Det.total_tight h lj)
  apply (Det.build_ok pg h nl lj le_rfl univ Finish.white Finish.white_nn).bind
  exact fun _ _ _ out => finishBoth_ok pg h pl (by rwa [card_univ]) out

def generate (G : SimpleGraph α) :=
  let L := digits (Fintype.card α)
  let J := digits L
  let d := Schedule.depth L J
  if 28 ≤ J then large G J d (Schedule.start L d) else Sharp.Halve.generate G

theorem checked (pg : Perfect G) :
    Checked G univ ((2^27+2^18)*rowscale (Fintype.card α)) (generate G) (Finish.End G) := by
  unfold generate
  dsimp only
  split
  next big =>
    rw [rowscale,← mul_assoc]
    exact large_ok pg (Schedule.profile (Schedule.digits_ge_one _) big)
      (Schedule.digits_ge_one _) (Schedule.digits_bound _) (Schedule.digits_bound _)
  next small =>
    exact (Sharp.Halve.checked G (by omega)).pad (Nat.mul_le_mul_right _ (by decide))

def formulation (G : SimpleGraph α) := LP.compile (generate G)

theorem exact_lp (pg : Perfect G) :
    let b := 2^28 * rowscale (Fintype.card α)
    let Q := formulation G
    Exact G Q b ∧ Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b :=
  Sharp.precise_of_checked (k:=28) pg (checked pg) (by decide) (by decide)

end Lemmata.PerfectComm.Paper.Det.Final
