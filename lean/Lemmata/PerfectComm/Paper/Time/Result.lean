module

public import Lemmata.PerfectComm.Paper.Time.Generator

@[expose] public section

/-! Generation times, counted in transitions of a deterministic Turing
machine. The deterministic stage with public anchors uses the very graph
of decisions from the paper. For the expected-time bound we use the
stronger deterministic construction from the separate sharp proof. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical StabGen
open Lemmata.PerfectComm (Perfect digits)
open Paper.Det (Final)

abbrev input {n : ℕ} (adj : Fin n → Fin n → Bool) :=
  (Binary.pack (Binary.matrix n adj)).bits

/-- The expected time claim needs only a randomized algorithm that may
ignore its random bits. The running time below is the first halting
transition, not an arbitrary time after the machine has stopped. -/
def HaltsAt {S : Type} (M : Turing.Machine S) (x y : Stack.Bits) (k : ℕ) :=
  M.run x k = (none,Turing.load y) ∧ ∀ j < k, (M.run x j).1 ≠ none

lemma first_halt {S : Type} {M : Turing.Machine S} {x y : Stack.Bits} {k : ℕ}
    (h : M.run x k = (none,Turing.load y)) : ∃ t ≤ k, HaltsAt M x y t := by
  let e : ∃ t, (M.run x t).1 = none := ⟨k,by rw [h]⟩
  let t := Nat.find e
  have ht : (M.run x t).1 = none := Nat.find_spec e
  have le : t ≤ k := Nat.find_min' e (by rw [h] : (M.run x k).1 = none)
  refine ⟨t,le,?_,fun _ l => Nat.find_min e l⟩
  have same (j : ℕ) (hj : t ≤ j) : M.run x j = M.run x t := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      have step : M.run x (j+1) = M.next (M.run x j) := by
        rw [Turing.Machine.run,Function.iterate_succ_apply']; rfl
      rw [step,ih]
      generalize M.run x t = c at ht ⊢
      rcases c with ⟨c,v⟩
      change c = none at ht
      rw [ht]; rfl
  exact (same k le).symm.trans h

/-- The actual deterministic construction, including the reserve call,
produces a sparse extended formulation with the coefficient 2²⁸.
The row count includes equalities and the extra normalization. -/
theorem deterministic_time :
    ∃ (S : Type) (_ : Fintype S) (M : Turing.Machine S) (C : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      2 ≤ n → Perfect G → (∀ i j, adj i j = true ↔ G.Adj i j) →
      (let b := 2^28 * rowscale n
       ∃ Q : LP.System (Fin n),
         (∃ k ≤ 2^(C * rowscale n), HaltsAt M (input adj) (Binary.document Q).bits k) ∧
         Binary.Decode.restore n (Binary.document Q).bits = some (Binary.Decode.packet Q) ∧
         LP.Coefficients Q ∧ Exact G Q b ∧ (LP.inequalities Q).card ≤ n + 2^b ∧
         Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b) := by
  obtain ⟨p,hp,c,hc⟩ := Time.paperBinary
  refine ⟨_,inferInstance,Turing.machine p,2 * Stack.factor p + c,?_⟩
  intro n G adj hn pg eq
  have pos : 0 < n := by omega
  let i : Binary.Instance := ⟨n,G,adj,pos,pg,eq⟩
  let _ : NeZero n := ⟨pos.ne'⟩
  let Q := Final.formulation G
  let b := 2^28 * rowscale n
  have large : 0 < rowscale n := Nat.mul_pos (digits_pos _) (pow_pos (digits_pos _) 2)
  have out : (p.execute (Binary.pack (Binary.matrix n adj))).1 = Binary.document Q := hp i
  have time : (p.execute (Binary.pack (Binary.matrix n adj))).2 ≤ 2^(c*rowscale n) := hc i
  obtain ⟨⟨k,hk,halt⟩,_⟩ := Turing.bounded p _ _ large out time
  obtain ⟨t,ht,at_t⟩ := first_halt halt
  have size : Exact G Q b ∧ Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b := by
    simpa only [Fintype.card_fin] using Final.exact_lp pg
  exact ⟨Q,⟨t,ht.trans hk,at_t⟩,Binary.Decode.restore_ok pos Q,LP.coefficients Q,size.1,
    size.1.inequalities.trans (Nat.le_add_left _ _),size.2⟩

/-- The 2¹⁸ guarantee, in expectation for every finite source of
randomness. The same machine and output work on every outcome,
so the worst-case time has this bound as well. -/
theorem expected_time :
    ∃ (S : Type) (_ : Fintype S) (M : Turing.Machine S) (C : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      2 ≤ n → Perfect G → (∀ i j, adj i j = true ↔ G.Adj i j) →
      (let b := communicationBits n
       ∃ (Q : LP.System (Fin n)) (k : ℕ),
         HaltsAt M (input adj) (Binary.document Q).bits k ∧ k ≤ 2^(C*rowscale n) ∧
         (∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 →
           ∑ ω, p ω * k ≤ (2:ℝ)^(C*rowscale n)) ∧
         Binary.Decode.restore n (Binary.document Q).bits = some (Binary.Decode.packet Q) ∧
         LP.Coefficients Q ∧ Exact G Q b ∧ (LP.inequalities Q).card ≤ n + 2^b ∧
         Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b) := by
  obtain ⟨S,fs,M,C,h⟩ := turing_generation
  refine ⟨S,fs,M,C,?_⟩
  intro n G adj hn pg eq
  obtain ⟨Q,⟨k,hk,halt⟩,_,decode,coeff,exactQ,size⟩ := h n G adj (by omega) pg eq
  obtain ⟨t,ht,at_t⟩ := first_halt halt
  have time := ht.trans hk
  rw [communicationBits,Nat.mul_assoc]
  refine ⟨Q,t,at_t,time,?_,decode,coeff,exactQ,exactQ.inequalities.trans (Nat.le_add_left _ _),size⟩
  intro Ω _ p _ hp
  rw [← sum_mul,hp,one_mul]
  exact_mod_cast time

end Lemmata.PerfectComm.Paper
