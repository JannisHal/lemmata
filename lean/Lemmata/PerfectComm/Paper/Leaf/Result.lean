module

public import Lemmata.PerfectComm.Paper.Leaf.Counts
public import Lemmata.PerfectComm.Deterministic.Coefficients

@[expose] public section

/-! Section 6's system, for both choices of merge. Even after the
last name test, normalization and all link equations fit within the
respective exponential bounds. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper.Leaf
open Finset Classical StabGen StabGen.LP
open Lemmata.PerfectComm (digits Perfect inc bit)
open Lemmata.XCLowerBounds (stabPolytope)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {U R K S : Finset α}
  {A B : Finset α → Prop} {V : Tree α Unit} {m k : ℕ} {v : α}
  {T : Transcript α} {z : Values α}

lemma room {c d n : ℕ} (p : 0 < d) (order : n+1 ≤ 2^d)
    (small : m+1 ≤ 2^k) (gap : m+k+6 ≤ c) :
    2*(n+1)*((m*d+1)*2^(m*d)*(4*(n+1))) ≤ 2^(c*d) := by
  have cap := Sharp.room_of_margin (c:=c-3) p small (by omega)
  have extra : 4*(n+1) ≤ 2^(3*d) := by
    have le : 2^2*2^d ≤ 2^(3*d) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_left 4 order).trans le
  calc
    _ = (m*d+1)*2^(m*d)*(n+1)*2*(4*(n+1)) := by ring
    _ ≤ 2^((c-3)*d)*2^(3*d) := Nat.mul_le_mul
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ order)).trans cap) extra
    _ = _ := by rw [← pow_add,← add_mul,show c-3+3=c by omega]

/-- Every checked deletion tree with terminal cliques can use the
leaf system of Section 6. The only inequalities are sign constraints. -/
theorem exact_of_checked {c : ℕ} (pg : Perfect G)
    (h : Checked G univ (m*rowscale (Fintype.card α)) V (StabGen.Finish.End G))
    (small : m+1 ≤ 2^k) (gap : m+k+6 ≤ c) :
    let b := c * rowscale (Fintype.card α)
    let T := mark V ∅
    let Q := system G T
    Exact G Q b ∧ Coefficients Q ∧ Q.card + 1 ≤ 2^b ∧ (columns Q).card ≤ 2^b ∧
      (inequalities Q).card ≤ Fintype.card α + disjointLeaves T ∧ T.leaves ≤ 2^b := by
  let n := Fintype.card α
  let d := rowscale n
  let b := c*d
  let T := mark V ∅
  let Q := system G T
  have log : digits n ≤ d := Nat.le_mul_of_pos_right _ (pow_pos (digits_pos _) 2)
  have p := (digits_pos n).trans_le log
  have order : n+1 ≤ 2^d := (below n).trans_le (Nat.pow_le_pow_right (by decide) log)
  have cap : 2*(n+1)*T.nodes ≤ 2^b :=
    (Nat.mul_le_mul_left _ ((mark_nodes V ∅).trans
      (Nat.mul_le_mul_right _ h.size.2.2.2))).trans (room p order small gap)
  have row : Q.card+1 ≤ 2^b := (size G T).trans cap
  have col : (columns Q).card ≤ 2^b := by
    apply (columns_size G T).trans
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans cap
  have more : 2^b ≤ 2^(2*b) := Nat.pow_le_pow_right (by decide) (by omega)
  have proj := exact_projection pg (valid h)
  refine ⟨⟨?_,proj,?_,row.trans more,col.trans more⟩,coefficients _,row,col,
    one_per_disjoint G T,?_⟩
  · rw [← proj]
    exact interpretation _
  · exact (card_filter_le _ _).trans ((Nat.le_succ Q.card).trans row)
  · apply (mark_leaves V ∅).trans
    refine le_trans (Nat.mul_le_mul_right _ h.size.2.2.1) ?_
    apply le_trans _ (room p order small gap)
    rw [mul_comm (2^_)]
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega : 0 < m*d+1)).trans
      (Nat.le_mul_of_pos_right _ (by omega)))

variable [StabGen.Labels α]

/-- Marked leaves for a public choice of successful lists. -/
theorem sampled (pg : Perfect G) :
    (let n := Fintype.card α
     let b := 2^18 * rowscale n
     let T := mark (Sample.generate G) ∅
     let Q := system G T
     Exact G Q b ∧ Coefficients Q ∧ Q.card + 1 ≤ 2^b ∧ (columns Q).card ≤ 2^b ∧
       (inequalities Q).card ≤ n + disjointLeaves T ∧ T.leaves ≤ 2^b) :=
  exact_of_checked (k:=18) pg (Sample.checked pg) (by decide) (by decide)

/-- Marked leaves for the merge with deterministic sampling and anchors. -/
theorem deterministic [Nonempty α] (pg : Perfect G) :
    (let n := Fintype.card α
     let b := 2^28 * rowscale n
     let T := mark (Det.Final.generate G) ∅
     let Q := system G T
     Exact G Q b ∧ Coefficients Q ∧ Q.card + 1 ≤ 2^b ∧ (columns Q).card ≤ 2^b ∧
       (inequalities Q).card ≤ n + disjointLeaves T ∧ T.leaves ≤ 2^b) :=
  exact_of_checked (k:=28) pg (Det.Final.checked pg) (by decide) (by decide)

end Lemmata.PerfectComm.Paper.Leaf
