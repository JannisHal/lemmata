module

public import Lemmata.PerfectComm.Deterministic.Time.BinaryInput
public import Lemmata.PerfectComm.Deterministic.Sharp.Generator
public import Lemmata.PerfectComm.Deterministic.Binary.Program
public import Lemmata.PerfectComm.Deterministic.Stack.Result
public import Lemmata.PerfectComm.Deterministic.Binary.Decode
public import Lemmata.PerfectComm.Deterministic.Coefficients
public import Lemmata.PerfectComm.Deterministic.Corollaries

@[expose] public section

/-!
# Deterministic construction of an exact stable-set extension

The size parameter is B(n) = digits(n) · digits(digits(n))², with
digits(n) = floor(log₂ n) + 1 for n > 0. The order of quantifiers in
`turing_generation` fixes one finite machine and one constant for
all input graphs and all orders. `Time.Run` charges bit
work on rational tables, including all searches and intermediate states.

The binary language in `Binary.Core` has only bit-tree constructors,
projections, conditionals, composition and structural folds. Its input
and output conventions are in `Binary.Input` and `Binary.Output`. `Exact`
includes both the projection identity and the archive's extension
predicate on a finite-dimensional space. `Stack.Result` proves the
translation to a standard five-tape Turing machine. The numerical
communication and extension-complexity bounds in the archive's own
interfaces follow from the same tree in `Corollaries`.
-/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Time Lemmata.PerfectComm

/-- A single deterministic generator for all nonempty perfect graphs.
Its total charged work, number of rows (including normalization), and
number of columns have the same single-exponential upper bound. -/
theorem deterministic_generation :
    ∃ (p : Prog) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n → Perfect G →
      ∃ Q : LP.System (Fin n),
        p.eval (graphInput G) = output Q ∧
        Run p (graphInput G) (output Q) (2^(C * rowscale n)) ∧
        Exact G Q (C * rowscale n) ∧
        Q.card + 1 ≤ 2^(C * rowscale n) ∧
        (LP.columns Q).card ≤ 2^(C * rowscale n) := by
  obtain ⟨H,deep,wide⟩ := constants
  obtain ⟨p,c,run⟩ := program deep wide
  let K := bitConst H+1
  let C := c+2*K
  refine ⟨p,C,?_⟩
  intro n G pos pg
  let _ : NeZero n := ⟨pos.ne'⟩
  let Q := formulation 12 H G
  have work := run n G pg
  have exactQ : Exact G Q (K*rowscale n) := by
    simpa only [Fintype.card_fin] using certified deep wide pg
  have t : 2^(c*rowscale n) ≤ 2^(C*rowscale n) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  have small : K*rowscale n ≤ C*rowscale n :=
    Nat.mul_le_mul_right _ (by unfold C; omega)
  have size : 2^(2*(K*rowscale n)) ≤ 2^(C*rowscale n) := by
    rw [← Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  refine ⟨Q,work.eval,work.mono t,?_,exactQ.constraints.trans size,exactQ.columnBound.trans size⟩
  exact ⟨exactQ.extension,exactQ.projected,
    exactQ.inequalities.trans (Nat.pow_le_pow_right (by decide) small),
    exactQ.constraints.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ small)),
    exactQ.columnBound.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ small))⟩

/-- The same result for the executable interpreter on normalized rationals.
Its output tape and charged work are both computed by `Prog.execute`. -/
theorem rational_generation :
    ∃ (p : Prog) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      0 < n → Perfect G → (∀ i j, adj i j = true ↔ G.Adj i j) →
      let result := p.execute (Tape.adjacency n adj)
      ∃ Q : LP.System (Fin n),
        result.1.read = output Q ∧
        result.2 ≤ 2^(C * rowscale n) ∧
        Exact G Q (C * rowscale n) ∧
        Q.card + 1 ≤ 2^(C * rowscale n) ∧
        (LP.columns Q).card ≤ 2^(C * rowscale n) := by
  obtain ⟨p,C,h⟩ := deterministic_generation
  refine ⟨p,C,fun n G adj pos pg eq => ?_⟩
  obtain ⟨Q,_,run,exactQ,rows,cols⟩ := h n G pos pg
  obtain ⟨out,time⟩ := run.execute _ (Tape.read_adjacency G adj eq)
  exact ⟨Q,out,time,exactQ,rows,cols⟩

/-- The sharper generator retains the numerical coefficient 2^18 for *all*
rows, including the normalization, and for all columns. The independent
constant C controls charged work on the rational tape. -/
theorem precise_generation :
    ∃ (p : Prog) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      0 < n → Perfect G → (∀ i j, adj i j = true ↔ G.Adj i j) →
      let result := p.execute (Tape.adjacency n adj)
      let b := 2^18 * rowscale n
      ∃ Q : LP.System (Fin n),
        result.1.read = output Q ∧
        result.2 ≤ 2^(C * rowscale n) ∧
        Exact G Q b ∧ Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b := by
  obtain ⟨p,C,h⟩ := preciseProgram
  refine ⟨p,C,fun n G adj pos pg eq => ?_⟩
  let _ : NeZero n := ⟨pos.ne'⟩
  have run := h n G pg
  obtain ⟨out,time⟩ := run.execute _ (Tape.read_adjacency G adj eq)
  refine ⟨Sharp.formulation G,out,time,?_⟩
  simpa only [Fintype.card_fin] using Sharp.precise pg

/-- End-to-end binary generation. There is one finite bit-tree program
for all input orders. Its counter includes reading the Boolean matrix,
the complete rational simulation and writing the sparse formulation as
a list of binary natural numbers. `Binary.stream_injective` proves that
the resulting bitstream identifies the system uniquely for fixed n. -/
theorem binary_generation :
    ∃ (p : Binary.BitProg) (C : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      0 < n → Perfect G → (∀ i j, adj i j = true ↔ G.Adj i j) →
      let result := p.execute (Binary.pack (Binary.matrix n adj))
      let b := 2^18 * rowscale n
      ∃ Q : LP.System (Fin n),
        result.1 = Binary.document Q ∧
        result.2 ≤ 2^(C * rowscale n) ∧
        Exact G Q b ∧ Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b := by
  obtain ⟨p,hp,C,hc⟩ := Binary.program
  refine ⟨p,C,fun n G adj pos pg eq => ?_⟩
  let i : Binary.Instance := ⟨n,G,adj,pos,pg,eq⟩
  let _ : NeZero n := ⟨pos.ne'⟩
  refine ⟨Sharp.formulation G,hp i,hc i,?_⟩
  simpa only [Fintype.card_fin] using Sharp.precise pg

/-- One deterministic five-tape Turing machine for all orders and
perfect input graphs. Its only input is the Boolean adjacency matrix.
It halts with the exact sparse extension on tape one and the other
four tapes blank. Both running time and I/O length are in bits.
The numerical coefficient 2^18 bounds rows and columns. -/
theorem turing_generation :
    ∃ (S : Type) (_ : Fintype S) (M : Turing.Machine S) (C : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      0 < n → Perfect G → (∀ i j, adj i j = true ↔ G.Adj i j) →
      let input := (Binary.pack (Binary.matrix n adj)).bits
      let b := 2^18 * rowscale n
      ∃ Q : LP.System (Fin n),
        (∃ k ≤ 2^(C * rowscale n),
          M.run input k = (none,Turing.load (Binary.document Q).bits)) ∧
        input.length + (Binary.document Q).bits.length ≤ 2^(C * rowscale n) ∧
        Binary.Decode.restore n (Binary.document Q).bits = some (Binary.Decode.packet Q) ∧
        LP.Coefficients Q ∧ Exact G Q b ∧
        Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b := by
  obtain ⟨p,C,h⟩ := binary_generation
  refine ⟨_,inferInstance,Turing.machine p,2 * Stack.factor p + C,?_⟩
  intro n G adj pos pg eq
  obtain ⟨Q,out,time,exactQ⟩ := h n G adj pos pg eq
  have large : 0 < rowscale n := Nat.mul_pos (digits_pos _) (pow_pos (digits_pos _) 2)
  obtain ⟨steps,io⟩ := Turing.bounded p _ _ large out time
  exact ⟨Q,steps,io,Binary.Decode.restore_ok pos Q,LP.coefficients Q,exactQ⟩

/-- Distinct formulations on the same vertex set have distinct
halting tape configurations. -/
theorem tapes_injective {n : ℕ} :
    Function.Injective (fun Q : LP.System (Fin n) => Turing.load (Binary.document Q).bits) :=
  Turing.load_injective.comp Binary.stream_injective

end Lemmata.PerfectComm.StabGen
