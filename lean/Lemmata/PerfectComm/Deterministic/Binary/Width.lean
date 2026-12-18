module

public import Lemmata.PerfectComm.Deterministic.Binary.Fraction
public import Lemmata.PerfectComm.Deterministic.Binary.Count

@[expose] public section

/-! Relating binary lengths to the width certificates of the rational
interpreter. In particular all partial sums have a uniform bit bound. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open StabGen.Time (Tape Bits Fits)
variable {r z : I → ℚ} {A B : I → Tape} {P Q : I → List Tape}

theorem rat_size {x : ℚ} {n : ℕ} (e : Bits (x:ℝ) n) :
    size x ≤ 3*(1+(n+1)*4)+2 := by
  have b := Tape.height_le.mpr e
  rw [Tape.height,Nat.clog_le_iff_le_pow (by decide : 1 < 2),max_le_iff] at b
  have v := size_nat_le b.2
  have l := size_nat_le (show x.num.toNat ≤ 2^n by omega)
  have r := size_nat_le (show (-x.num).toNat ≤ 2^n by omega)
  change size x.num.toNat + size (-x.num).toNat + 1 + size x.den + 1 ≤ _
  omega

theorem rat_bits (x : ℚ) : Bits (x:ℝ) (size x) := by
  rw [← Tape.height_le,Tape.height,Nat.clog_le_iff_le_pow (by decide : 1 < 2),max_le_iff]
  have up (n : ℕ) (h : size n ≤ size x) : n < 2^size x :=
    Nat.size_le.mp ((len_nat n).trans h)
  have d : size x = size x.num.toNat + size (-x.num).toNat + 1 + size x.den + 1 := rfl
  have := up x.num.toNat (by omega)
  have := up (-x.num).toNat (by omega)
  exact ⟨by omega,(up x.den (by omega)).le⟩

theorem tape_size {x : Tape} {n : ℕ} (h : Fits x.read n) :
    size x ≤ 1+n*(3*(1+(n+1)*4)+2+1) := by
  have sm : ∀ q ∈ x, size q ≤ 3*(1+(n+1)*4)+2 :=
    fun q m => rat_size (h.2 _ (List.mem_map_of_mem (f:=Rat.cast) m))
  exact (size_list sm).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (show x.length ≤ n by simpa [Tape.read] using h.1)) _)

theorem tape_fits (x : Tape) : Fits x.read (size x) := by
  refine ⟨by simpa [Tape.read] using length_le_size x,?_⟩
  intro q h
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
  exact (rat_bits r).mono (size_mem m)

theorem sum_bits (x : Tape) :
    Bits (x.sum:ℝ) (x.length*(size x+1)) := by
  have k := Time.Bits.list_sum (L:=x.read) (tape_fits x).2
  simpa only [Tape.read,List.length_map,Rat.cast_list_sum] using k

theorem sum_size {L M : Tape} (suf : L <:+ M) :
    size L.sum ≤ 3*(1+(M.length*(size M+1)+1)*4)+2 := by
  apply rat_size
  exact (sum_bits L).mono (Nat.mul_le_mul suf.length_le (Nat.add_le_add_right (size_suffix suf) 1))

theorem Can.qsum (h : Can s A) : Can s (fun i => (A i).sum) := by
  have len := (h.length.mul (h.bound.add (Small.const _ 1))).add (Small.const _ 1)
  have sm := (Small.const _ 1).add (len.mul (Small.const _ 4))
  have eq (x : Tape) : x.foldr (·+·) 0 = x.sum := by
    induction x <;> simp [*]
  apply Can.congr _ (fun i => eq (A i))
  apply h.foldr (fixed _ 0) (fun _ => (·+·))
    (((Small.const _ 3).mul sm).add (Small.const _ 2))
  · intro i l m
    rw [eq]
    exact sum_size m
  · intro J t f r x l _ k b
    exact k.qadd b

theorem tape_bound {s : Scope I} (h : Small s.base a)
    (b : ∀ i, Fits (A i).read (a i)) : Small s.base (fun i => size (A i)) := by
  have sm := (Small.const _ 1).add ((h.add (Small.const _ 1)).mul (Small.const _ 4))
  have t := (((Small.const _ 3).mul sm).add (Small.const _ 2)).add (Small.const _ 1)
  exact ((Small.const _ 1).add (h.mul t)).mono (fun i => tape_size (b i))

end Lemmata.PerfectComm.StabGen.Binary
