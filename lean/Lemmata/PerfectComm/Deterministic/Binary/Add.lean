module

public import Lemmata.PerfectComm.Deterministic.Binary.Recursion

@[expose] public section

/-! Binary addition, truncated subtraction, comparisons and shift-add
multiplication. No loop indexed by the value of an operand is needed. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

theorem sum_width {x y m n : ℕ} (a : x ≤ m) (b : y ≤ n) :
    size (x+y) ≤ 1 + (m.size+n.size+1)*4 := by
  apply (size_nat _).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.size_le.mpr
  rw [pow_succ]
  have k := a.trans_lt (Nat.size_le.mp (Nat.le_add_right m.size n.size))
  have l := b.trans_lt (Nat.size_le.mp (Nat.le_add_left n.size m.size))
  omega

theorem prod_width {x y m n : ℕ} (a : x ≤ m) (b : y ≤ n) :
    size (x*y) ≤ 1+(m.size+n.size)*4 := by
  apply (size_nat _).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (a.trans_lt (Nat.lt_size_self m)) (b.trans_lt (Nat.lt_size_self n))

namespace Can

theorem natBound (h : Can s a) : Small s.base (fun i => 1+(a i).size*4) :=
  (Small.const _ 1).add (h.digits.mul (Small.const _ 4))

theorem succ (h : Can s a) : Can s (fun i => a i+1) := by
  apply h.byBits (fun _ x => x+1) (fixed _ 1)
    ((Small.const _ 1).add (((h.digits.add (Small.const _ (1:ℕ).size)).add
      (Small.const _ 1)).mul (Small.const _ 4))) (fun _ _ q => sum_width q le_rfl)
  intro J t f r x u hx hu prev
  apply (hu.ite (prev.bit (fixed _ false)) (hx.bit (fixed _ true))).congr
  intro j
  cases u j <;> simp [Nat.bit_val]
  omega

theorem pred (h : Can s a) : Can s (fun i => a i-1) := by
  apply h.byBits (fun _ x => x-1) (fixed _ 0) h.natBound
    (fun _ x q => len_mono ((Nat.sub_le x 1).trans q))
  intro J t f r x u hx hu prev
  apply (hu.ite (hx.bit (fixed _ false))
    (hx.natZero.ite (fixed _ 0) (prev.bit (fixed _ true)))).congr
  intro j
  cases u j <;> simp [Nat.bit_val]
  split_ifs <;> omega

theorem xor (h : Can s p) (k : Can s q) : Can s (fun i => p i ^^ q i) :=
  (h.ite k.bnot k).congr (fun i => by cases p i <;> cases q i <;> rfl)

theorem add (h : Can s a) (k : Can s b) : Can s (fun i => a i+b i) := by
  apply h.bigEndian k (fun _ x y => x+y) (fixed _ 0)
    ((Small.const _ 1).add (((h.digits.add k.digits).add (Small.const _ 1)).mul (Small.const _ 4)))
    (fun _ _ _ l r => sum_width l r)
  intro J t f r x y u v _ _ hu hv prev
  apply (((hu.band hv).ite prev.succ prev).bit (hu.xor hv)).congr
  intro j
  cases u j <;> cases v j <;> simp [Nat.bit_val] <;> omega

theorem diffBit (_h : Can s a) (_k : Can s b) (hu : Can s p) (hv : Can s q)
    (xy : Can s (fun i => a i-b i)) (yx : Can s (fun i => b i-a i)) :
    Can s (fun i => Nat.bit (p i) (a i) - Nat.bit (q i) (b i)) := by
  have two := xy.bit (fixed _ false)
  apply (hu.ite (hv.ite two (yx.natZero.ite two.succ (fixed _ 0)))
    (hv.ite two.pred two)).congr
  intro j
  cases p j <;> cases q j <;> simp [Nat.bit_val] <;> (try split_ifs) <;> omega

theorem subs (h : Can s a) (k : Can s b) :
    Can s (fun i => (a i-b i,b i-a i)) := by
  apply h.bigEndian k (fun _ x y => (x-y,y-x)) (fixed _ (0,0))
    ((h.natBound.add k.natBound).add (Small.const _ 1))
  · intro i x y l r
    rw [size_pair]
    exact Nat.add_le_add_right (Nat.add_le_add (len_mono ((Nat.sub_le ..).trans l))
      (len_mono ((Nat.sub_le ..).trans r))) _
  · intro J t f r x y u v hx hy hu hv prev
    exact (hx.diffBit hy hu hv prev.fst prev.snd).pair (hy.diffBit hx hv hu prev.snd prev.fst)

theorem sub (h : Can s a) (k : Can s b) : Can s (fun i => a i-b i) :=
  (h.subs k).fst

theorem le (h : Can s a) (k : Can s b) : Test s (fun i => a i ≤ b i) :=
  (h.sub k).natZero.congr (fun _ => Nat.sub_eq_zero_iff_le)

theorem lt (h : Can s a) (k : Can s b) : Test s (fun i => a i < b i) :=
  (k.le h).not.congr (fun _ => not_le)

theorem eq (h : Can s a) (k : Can s b) : Test s (fun i => a i = b i) :=
  ((h.le k).and (k.le h)).congr (fun _ => le_antisymm_iff.symm)

theorem mul (h : Can s a) (k : Can s b) : Can s (fun i => a i*b i) := by
  apply h.byBits (fun i x => x*b i) ((fixed _ 0).congr (fun _ => by simp))
    ((Small.const _ 1).add ((h.digits.add k.digits).mul (Small.const _ 4)))
    (fun _ _ r => prod_width r le_rfl)
  intro J t f r x u _ hu prev
  have double := prev.bit (fixed _ false)
  apply (hu.ite (double.add (k.pull r)) double).congr
  intro j
  cases u j <;> simp [Nat.bit_val] <;> ring

end Can
end Lemmata.PerfectComm.StabGen.Binary
