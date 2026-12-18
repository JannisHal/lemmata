module

public import Lemmata.PerfectComm.Deterministic.Binary.Add

@[expose] public section

/-! Conversion between unary loop fuel and binary numbers. Untrusted
indices are clipped to list length before building a tally. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

theorem mark_bit (b : Bool) (x : ℕ) :
    (if b then () :: (mark x ++ mark x) else mark x ++ mark x) = mark (Nat.bit b x) := by
  rw [Nat.bit_val,two_mul]
  cases b <;> simp [mark,List.replicate_succ]

theorem digits_size {n : ℕ} (p : n ≠ 0) : n.size = Nat.log 2 n + 1 := by
  exact Nat.le_antisymm (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) _))
    (Nat.lt_size.mpr (Nat.pow_log_le_self _ p))

omit [Wire α] in
theorem head_index (L : List α) (a : ℕ) (x : α) : (L.drop a).headD x = L[a]?.getD x := by
  have eq : (L.drop a)[0]? = L[a]? := by rw [List.getElem?_drop,Nat.add_zero]
  rw [← eq]
  cases L.drop a <;> rfl

namespace Can

theorem unary (h : Can s a) (k : Small s.base a) : Can s (fun i => mark (a i)) := by
  apply h.byBits (fun _ x => mark x) (nil _ Unit)
    (((Small.const _ 2).mul k).add (Small.const _ 1))
  · intro i x le
    rw [size_mark]
    omega
  · intro J t f r x u _ hu prev
    have d := prev.append prev
    exact (hu.ite ((fixed _ ()).cons d) d).congr (fun _ => mark_bit ..)

theorem natural (h : Can s (fun i => mark (a i))) : Can s a := by
  apply h.times (fun _ j => j) (fixed _ 0)
    ((Small.const _ 1).add (h.count.mul (Small.const _ 4)))
  · intro i j le
    exact (size_tally j).trans (by omega)
  · intro J t f r l le _ prev
    exact prev.succ

theorem nlength (h : Can s L) : Can s (fun i => (L i).length) := h.tally.natural

theorem ndigits (h : Can s a) : Can s (fun i => Nat.log 2 (a i) + 1) := by
  apply h.natZero.branch
  · intro J t f r e
    exact (fixed t 1).congr (fun j => by rw [e]; rfl)
  · intro J t f r e
    exact (h.binary.nlength.pull r).congr
      (fun j => (Nat.size_eq_bits_len _).trans (digits_size (e j)))

theorem pow2 (h : Can s a) (k : Small s.base a) : Can s (fun i => 2^(a i)) := by
  apply (h.unary k).times (fun _ j => 2^j) (fixed _ 1)
    ((Small.const _ 1).add ((k.add (Small.const _ 1)).mul (Small.const _ 4)))
  · intro i j le
    exact size_nat_le (Nat.pow_le_pow_right (by decide) le)
  · intro J t f r l le _ prev
    exact (prev.bit (fixed _ false)).congr (fun _ => by rw [Nat.bit_val,pow_succ]; simp [mul_comm])

theorem range (h : Can s a) (k : Small s.base a) : Can s (fun i => List.range (a i)) := by
  apply Can.congr _ (fun i => List.map_id (l:=List.range (a i)))
  apply (h.unary k).tabulate (fun _ => id)
    ((Small.const _ 1).add (k.mul (Small.const _ 4)))
  · intro i j le
    exact (size_tally j).trans (by omega)
  · intro J t f r l le n
    exact n.natural

theorem takeN (h : Can s L) (n : Can s a) :
    Can s (fun i => (L i).take (a i)) := by
  apply (h.nlength.le n).branch
  · intro J t f r e
    exact (h.pull r).congr (fun _ => (List.take_of_length_le (e _)).symm)
  · intro J t f r e
    exact (h.pull r).take ((n.pull r).unary ((h.length.reindex r.scale).mono
      (fun j => (lt_of_not_ge (e j)).le)))

theorem dropN (h : Can s L) (n : Can s a) :
    Can s (fun i => (L i).drop (a i)) := by
  apply (h.nlength.le n).branch
  · intro J t f r e
    exact (nil t α).congr (fun _ => (List.drop_eq_nil_of_le (e _)).symm)
  · intro J t f r e
    exact (h.pull r).drop ((n.pull r).unary ((h.length.reindex r.scale).mono
      (fun j => (lt_of_not_ge (e j)).le)))

theorem getD (h : Can s L) (n : Can s a) (k : Can s x) :
    Can s (fun i => (L i)[a i]?.getD (x i)) :=
  ((h.dropN n).headD k).congr (fun _ => head_index ..)

end Can
end Lemmata.PerfectComm.StabGen.Binary
