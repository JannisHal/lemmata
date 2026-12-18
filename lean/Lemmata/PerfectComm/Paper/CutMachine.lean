module

public import Lemmata.PerfectComm.Paper.CutTime
public import Lemmata.PerfectComm.Paper.Time.Result

@[expose] public section

/-! The weighted cut on a binary machine. Encode the rational input tape
using signed numerators and positive denominators. Read the tags and
two vertex sets back from the output bits. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper.Cut
open Finset StabGen StabGen.Sharp StabGen.Time Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm (digits)

/-- Compile a rational program and emit the natural numbers in its output.
It suffices to bound the work counter on inputs satisfying the promise. -/
private theorem polynomial_machine (p : Prog) (c : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (M : Turing.Machine S) (C : ℕ),
      ∀ u : Tape, (p.execute u).2 ≤ (2*(u.width+1))^c →
      let x := (Binary.pack u).bits
      let y := (Binary.pack (Binary.toNumbers (p.execute u).1)).bits
      ∃ k ≤ (2*(x.length+1))^C, HaltsAt M x y k := by
  let I := {u : Tape // (p.execute u).2 ≤ (2*(u.width+1))^c}
  let s : World I :=
    { scale i := digits (Binary.size i.val)
      positive i := digits_pos _
      input _ := []
      bounded := ⟨0,fun _ => Fits.nil _⟩ }
  have bound : Small s (fun i => Binary.size i.val) :=
    ⟨1,fun i => by rw [budget,one_mul]; exact (below _).le⟩
  let D : Binary.Scope I := ⟨s,fun i => Binary.pack i.val,bound⟩
  have raw : Binary.Can D (fun i => i.val) :=
    (Binary.source D).cast (fun _ => rfl)
  have width : Small s (fun i => i.val.width) :=
    bound.mono (fun i => Tape.width_le.mpr (Binary.tape_fits _))
  have cost : Small s (fun i => (p.execute i.val).2) :=
    (((Small.const s 2).mul (width.add (Small.const s 1))).pow c).mono (fun i => i.property)
  obtain ⟨q,hq,d,hd⟩ := (raw.simulate p cost).toNumbers
  refine ⟨_,inferInstance,Turing.machine q,2 * Stack.factor q + d,?_⟩
  intro u work x y
  let i : I := ⟨u,work⟩
  obtain ⟨⟨k,hk,halt⟩,_⟩ := Turing.bounded q _ _ (s.positive i) (hq i) (hd i)
  obtain ⟨t,ht,first⟩ := first_halt halt
  refine ⟨t,ht.trans (hk.trans ?_),first⟩
  change 2^((2 * Stack.factor q + d)*digits (Binary.size u)) ≤ _
  rw [mul_comm, pow_mul]
  apply Nat.pow_le_pow_left
  rw [digits,pow_succ',show x.length = Binary.size u from Binary.Cell.length_bits _]
  apply Nat.mul_le_mul_left
  by_cases z : Binary.size u = 0
  · simp [z]
  exact (Nat.pow_log_le_self _ z).trans (Nat.le_succ _)

/-- Lemma 4.2 in bit complexity. One fixed machine returns a valid
alternative in polynomial time in the actual number of input bits. -/
theorem turing_cut :
    ∃ (S : Type) (_ : Fintype S) (M : Turing.Machine S) (C : ℕ),
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
        (w : Fin n → ℚ), (∀ i j, adj i j = true ↔ G.Adj i j) → No5 G →
      (let μ := fun i => (w i : ℝ)
       NN μ → 0 < Weighted.mass μ univ →
       let x := (Binary.pack (input adj w)).bits
       ∃ y k, k ≤ (2*(x.length+1))^C ∧ HaltsAt M x y k ∧
         Result G μ univ (Binary.Decode.read (Binary.Decode.numbers y))) := by
  obtain ⟨p,c,hp⟩ := polynomial_cut
  obtain ⟨S,fs,M,C,h⟩ := polynomial_machine p c
  refine ⟨S,fs,M,C,?_⟩
  intro n _ G adj w hG free μ nn pos x
  obtain ⟨choice,valid,out,cost⟩ := hp n G adj w hG free nn pos
  obtain ⟨k,hk,run⟩ := h (input adj w) cost
  refine ⟨_,k,hk,run,?_⟩
  have eq : Binary.toNumbers (p.execute (input adj w)).1 = Binary.Decode.nums (enc choice) := by
    simp [Binary.Decode.nums,← out,Tape.read,Binary.toNumbers,Function.comp_def,Tape.cast_floor]
  rw [Binary.Decode.numbers_pack,eq,Binary.Decode.roundtrip]
  exact valid

end Lemmata.PerfectComm.Paper.Cut
