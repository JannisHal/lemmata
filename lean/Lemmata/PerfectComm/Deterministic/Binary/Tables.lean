module

public import Lemmata.PerfectComm.Deterministic.Binary.Width

@[expose] public section

/-! Framing, splitting and parsing length-prefixed tables using
binary lengths and bounded iteration. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open StabGen.Time (Tape Bits Fits)
variable {r z : I → ℚ} {A B : I → Tape} {P Q : I → List Tape}

theorem size_prefix {l m : List α} (e : l <+: m) : size l ≤ size m := by
  obtain ⟨t,rfl⟩ := e
  have aux : ∀ L : List α, 1 ≤ size L := by
    intro L
    cases L <;> simp
  have := size_append l t
  have := aux t
  omega

theorem size_tail (l : List α) : size l.tail ≤ size l := by
  cases l with
  | nil => exact le_rfl
  | cons h t => rw [List.tail_cons,size_cons]; omega

theorem size_left (x : Tape) : size x.left ≤ size x :=
  (size_prefix (List.take_prefix ..)).trans (size_tail _)

theorem size_right (x : Tape) : size x.right ≤ size x :=
  (size_suffix (List.drop_suffix ..)).trans (size_tail _)

theorem size_rat_nat (n : ℕ) : size (n:ℚ) ≤ 1+n*4+10 := by
  change size ((n:ℚ).num.toNat) + size (-(n:ℚ).num).toNat + 1 + size (n:ℚ).den + 1 ≤ _
  rw [Rat.num_natCast,Rat.den_natCast,Int.toNat_natCast,Int.toNat_of_nonpos (by omega),
    show size (0:ℕ) = 1 from rfl,show size (1:ℕ) = 5 from rfl]
  have := size_tally n
  omega

theorem size_frame (l : List Tape) : size (Tape.frame l) ≤ 14*size l := by
  induction l with
  | nil => decide
  | cons x l ih =>
    change size ((x.length : ℚ)::(x ++ Tape.frame l)) ≤ _
    rw [size_cons,size_cons]
    have := size_rat_nat x.length
    have := size_append x (Tape.frame l)
    have := length_le_size x
    omega

theorem size_flatten (l : List (List α)) : size l.flatten ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [List.flatten_cons,size_cons]
    have := size_append x l.flatten
    omega

def unread (x : Tape) (j : ℕ) := Tape.right^[j] x

theorem unread_size (x : Tape) (j : ℕ) : size (unread x j) ≤ size x := by
  induction j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [unread,Function.iterate_succ_apply']
    exact (size_right _).trans ih

def segment (x : Tape) : List Tape := if x = [] then [] else [x.left]

theorem parse_next (x : Tape) (j : ℕ) :
    Tape.parseN (j+1) x = Tape.parseN j x ++ segment (unread x j) := by
  induction j generalizing x with
  | zero =>
    cases x with
    | nil => simp [Tape.parseN,unread,segment]
    | cons h t => simp [Tape.parseN,unread,segment]
  | succ j ih =>
    cases x with
    | nil =>
      have e : unread [] (j+1) = [] :=
        Function.iterate_fixed (f:=Tape.right) (x:=[]) rfl _
      simp [Tape.parseN,e,segment]
    | cons h t =>
      simp only [Tape.parseN,List.cons_append]
      rw [ih]
      rfl

theorem parse_size (x : Tape) (j : ℕ) :
    size (Tape.parseN j x) ≤ 1+j*(size x+1) := by
  induction j generalizing x with
  | zero => simp [Tape.parseN]
  | succ j ih =>
    cases x with
    | nil => simp [Tape.parseN]
    | cons h t =>
      rw [Tape.parseN,size_cons,Nat.succ_mul]
      have := (ih (Tape.right (h::t))).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left j (Nat.add_le_add_right (size_right _) 1)) _)
      have := size_left (h::t)
      omega

namespace Can

theorem flatten {L : I → List (List α)} (h : Can s L) : Can s (fun i => (L i).flatten) := by
  have eq (l : List (List α)) : l.foldr (·++·) [] = l.flatten := by
    induction l <;> simp [*]
  apply Can.congr _ (fun i => eq (L i))
  apply h.foldr (fixed _ []) (fun _ => (·++·)) h.bound
  · intro i l m
    rw [eq]
    exact (size_flatten l).trans (size_suffix m)
  · intro J t f r x l _ k b
    exact k.append b

theorem natTape (h : Can s a) : Can s (fun i => Tape.nat (a i)) := h.natRat.single

theorem boolTape (h : Can s p) : Can s (fun i => Tape.bool (p i)) :=
  (h.ite (fixed _ (1:ℚ)) (fixed _ 0)).single

theorem pairTape (h : Can s A) (k : Can s B) : Can s (fun i => Tape.pair (A i) (B i)) :=
  h.nlength.natRat.cons (h.append k)

theorem frame (h : Can s P) : Can s (fun i => Tape.frame (P i)) := by
  apply h.foldr (fixed _ []) (fun _ => Tape.pair) ((Small.const _ 14).mul h.bound)
  · intro i l m
    exact (size_frame l).trans (Nat.mul_le_mul_left _ (size_suffix m))
  · intro J t f r x l _ k b
    exact k.pairTape b

theorem head (h : Can s A) : Can s (fun i => (A i).head) := h.headD (fixed _ 0)

theorem left (h : Can s A) : Can s (fun i => (A i).left) := h.tail.takeN h.head.qfloor

theorem right (h : Can s A) : Can s (fun i => (A i).right) := h.tail.dropN h.head.qfloor

theorem partTable (h : Can s A) : Can s (fun i => segment (A i)) :=
  h.isNil.ite (nil _ _) h.left.single

theorem parse (h : Can s A) : Can s (fun i => (A i).parse) := by
  let S := fun i j => (unread (A i) j,Tape.parseN j (A i))
  have b := h.length.mul (h.bound.add (Small.const _ 1))
  suffices hh : Can s (fun i => S i (A i).length) from hh.snd
  apply h.tally.times S (h.pair (nil _ _))
    ((h.bound.add ((Small.const _ 1).add b)).add (Small.const _ 1))
  · intro i j le
    unfold S
    rw [size_pair]
    exact Nat.add_le_add_right (Nat.add_le_add (unread_size ..)
      ((parse_size ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))) _
  · intro J t f r l le _ prev
    apply (prev.fst.right.pair (prev.snd.append prev.fst.partTable)).congr
    intro j
    simp only [S,parse_next]
    exact Prod.ext (Function.iterate_succ_apply' Tape.right _ _).symm rfl

end Can
end Lemmata.PerfectComm.StabGen.Binary
