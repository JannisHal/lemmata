module

public import Lemmata.PerfectComm.Deterministic.Binary.Index

@[expose] public section

/-! Natural numbers have canonical little-endian binary expansions.
Tally iteration and arithmetic on arbitrary binary magnitudes are separate. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

theorem bits_pos {n : ℕ} (p : n ≠ 0) : n.bits = n.bodd :: n.div2.bits := by
  have nz : n.div2 = 0 → n.bodd = true := by
    intro e
    by_contra! h
    have := Nat.bit_bodd_div2 n
    rw [e,Bool.eq_false_iff.mpr h,Nat.bit_val] at this
    exact p (by simpa using this.symm)
  exact (congrArg Nat.bits (Nat.bit_bodd_div2 n)).symm.trans (Nat.bits_append_bit _ _ nz)

def value (L : List Bool) := L.foldr Nat.bit 0

@[simp] theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n; rfl
    have lt : n.div2 < n := by rw [Nat.div2_val]; omega
    rw [bits_pos zero]
    change Nat.bit n.bodd (value n.div2.bits) = n
    rw [ih n.div2 lt,Nat.bit_bodd_div2]

instance : Wire ℕ where
  pack n := pack n.bits
  inj := by
    intro x y h
    have e : x.bits = y.bits := Wire.inj h
    simpa using congrArg value e

theorem pack_nat (n : ℕ) : pack n = pack n.bits := rfl
theorem size_nat (n : ℕ) : size n ≤ 1 + n.size * 4 := by
  rw [← Nat.size_eq_bits_len]
  exact size_list (L:=n.bits) (b:=3) (fun _ _ => size_bool _)

theorem len_nat (n : ℕ) : n.size ≤ size n :=
  (Nat.size_eq_bits_len n).symm.le.trans (length_le_size n.bits)

theorem len_mono {n m : ℕ} (h : n ≤ m) : size n ≤ 1 + m.size*4 :=
  (size_nat n).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.size_le_size h)) _)

theorem size_nat_le {n m : ℕ} (h : n ≤ 2^m) : size n ≤ 1+(m+1)*4 := by
  apply (size_nat n).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  exact Nat.size_le.mpr (by
    rw [pow_succ]
    have : 0 < (2:ℕ)^m := by positivity
    omega)

theorem size_tally (n : ℕ) : size n ≤ 1+n*4 := by
  have l : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  exact (size_nat n).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _)

theorem bits_nil (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    exact (value_bits n).symm.trans (by rw [h]; rfl)
  · rintro rfl; rfl

theorem low_bit (n : ℕ) : n.bits.headD false = n.bodd := by
  by_cases h : n = 0
  · subst n; rfl
  · rw [bits_pos h]; rfl

theorem high_bits (n : ℕ) : n.bits.tail = n.div2.bits := by
  by_cases h : n = 0
  · subst n; rfl
  · rw [bits_pos h]; rfl

def part (n k : ℕ) := n / 2^k

@[simp] theorem part_zero (n : ℕ) : part n 0 = n := by simp [part]

theorem part_succ (n k : ℕ) : part n (k+1) = (part n k).div2 := by
  simp only [part,Nat.div2_val,Nat.div_div_eq_div_mul,pow_succ]

theorem part_le (n k : ℕ) : part n k ≤ n := Nat.div_le_self ..

theorem part_over {n k : ℕ} (h : n.size ≤ k) : part n k = 0 :=
  Nat.div_eq_of_lt (Nat.size_le.mp h)

theorem bits_part (n k : ℕ) : (part n k).bits = n.bits.drop k := by
  induction k with
  | zero => simp
  | succ k ih => rw [part_succ,← high_bits,ih,List.tail_drop]

namespace Can

theorem binary (h : Can s a) : Can s (fun i => (a i).bits) := h.cast (fun _ => rfl)

theorem digits (h : Can s a) : Small s.base (fun i => (a i).size) :=
  h.bound.mono fun _ => len_nat _

theorem natZero (h : Can s a) : Test s (fun i => a i = 0) :=
  h.binary.isNil.congr (fun _ => bits_nil _)

theorem bit (h : Can s a) (k : Can s p) :
    Can s (fun i => Nat.bit (p i) (a i)) := by
  apply (h.natZero.and k.bnot.test).branch
  · intro J t f r e
    apply (fixed _ 0).congr
    intro j
    exact (Nat.bit_eq_zero_iff.mpr ⟨(e j).1,Bool.not_eq_true' _ |>.mp (e j).2⟩).symm
  · intro J t f r e
    apply ((k.pull r).cons (h.binary.pull r)).cast
    intro j
    rw [pack_nat (Nat.bit _ _),Nat.bits_append_bit]
    intro m
    by_contra! no
    exact e j ⟨m,by simpa using no⟩

theorem low (h : Can s a) : Can s (fun i => (a i).bodd) :=
  (h.binary.headD (fixed _ false)).congr (fun _ => low_bit _)

theorem high (h : Can s a) : Can s (fun i => (a i).div2) :=
  h.binary.tail.cast (fun i => by rw [high_bits,pack_nat])

theorem shifted (h : Can s a) (k : Can s (fun i => mark (b i))) :
    Can s (fun i => part (a i) (b i)) :=
  (h.binary.drop k).cast (fun _ => by rw [pack_nat (part _ _),bits_part])

end Can
end Lemmata.PerfectComm.StabGen.Binary
