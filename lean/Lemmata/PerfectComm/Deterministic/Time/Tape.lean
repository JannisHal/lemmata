module

public import Lemmata.PerfectComm.Deterministic.Time.Machine

@[expose] public section

/-! Discrete execution. Each cell is a normalized rational. Programs
contain only natural-number constants. The following interpreter and
width function are computable Lean definitions. -/

namespace Lemmata.PerfectComm.StabGen.Time
open Finset

abbrev Tape := List ℚ

namespace Tape

def nat (i : ℕ) : Tape := [i]
def bool (b : Bool) : Tape := [if b then 1 else 0]
def pair (x y : Tape) : Tape := (x.length:ℚ) :: (x ++ y)
def frame (L : List Tape) : Tape := L.foldr pair []
def head (w : Tape) : ℚ := w.headD 0
def left (w : Tape) : Tape := w.tail.take ⌊head w⌋₊
def right (w : Tape) : Tape := w.tail.drop ⌊head w⌋₊

def parseN : ℕ → Tape → List Tape
  | 0,_ => []
  | _+1,[] => []
  | n+1,x::w => left (x::w) :: parseN n (right (x::w))

def parse (w : Tape) := parseN w.length w
def sort (L : List Tape) := L.toFinset.sort (· ≤ ·)

def height (q : ℚ) : ℕ := Nat.clog 2 (max q.num.natAbs q.den)

def width (w : Tape) : ℕ := w.foldr (fun q b => max (height q) b) w.length

def apply (o : Op) (w : Tape) : Tape :=
  let x := w.left
  let y := w.right
  match o with
  | .input => w
  | .blank => []
  | .lit n => nat n
  | .left => x
  | .right => y
  | .eq => bool (decide (x = y))
  | .le => bool (decide (x ≤ y))
  | .add => [x.head + y.head]
  | .neg => [-w.head]
  | .mul => [x.head * y.head]
  | .inv => [w.head⁻¹]
  | .floor => nat ⌊w.head⌋₊
  | .half => nat (⌊w.head⌋₊ / 2)
  | .digits => nat (Nat.log 2 ⌊w.head⌋₊ + 1)
  | .pow2 => nat (2^⌊w.head⌋₊)
  | .len => nat w.parse.length
  | .index => (x.parse[⌊y.head⌋₊]?).getD []
  | .append => x ++ y
  | .flatten => w.parse.flatten
  | .sorted => frame (sort w.parse)
  | .range => frame ((List.range ⌊w.head⌋₊).map nat)
  | .sum => [(w.parse.map head).sum]
  | .wrap => 0 :: w
  | .tail => w.tail

noncomputable section

def read (w : Tape) : Word := w.map Rat.cast

theorem read_inj : Function.Injective read := List.map_injective_iff.mpr Rat.cast_injective

theorem cast_floor (q : ℚ) : ⌊(q:ℝ)⌋₊ = ⌊q⌋₊ := by
  by_cases z : 0 ≤ q
  · rw [Nat.floor_eq_iff (Rat.cast_nonneg.mpr z)]
    exact_mod_cast (show (⌊q⌋₊:ℚ) ≤ q ∧ q < ↑⌊q⌋₊+1 from ⟨Nat.floor_le z,Nat.lt_floor_add_one q⟩)
  · rw [Nat.floor_of_nonpos (not_le.mp z).le,Nat.floor_of_nonpos]
    exact_mod_cast (not_le.mp z).le

@[simp] theorem read_nat (n : ℕ) : read (nat n) = enc n := by simp [read,nat]
@[simp] theorem read_bool (b : Bool) : read (bool b) = enc b := by cases b <;> simp [read,bool]
@[simp] theorem read_nil : read [] = [] := rfl
@[simp] theorem read_append (x y : Tape) : read (x ++ y) = read x ++ read y := List.map_append

@[simp] theorem read_pair (x y : Tape) : read (pair x y) = Word.pair (read x) (read y) := by
  simp [read,pair,Word.pair]

@[simp] theorem read_head (x : Tape) : (head x:ℝ) = Word.head (read x) := by
  cases x <;> simp [head,Word.head,read]

@[simp] theorem read_tail (x : Tape) : read x.tail = (read x).tail := by simp [read]

@[simp] theorem floor_head (x : Tape) : ⌊Word.head (read x)⌋₊ = ⌊head x⌋₊ := by
  rw [← read_head,cast_floor]

@[simp] theorem read_left (x : Tape) : read x.left = Word.left (read x) := by
  rw [left,Word.left,floor_head,← read_tail]
  exact List.map_take

@[simp] theorem read_right (x : Tape) : read x.right = Word.right (read x) := by
  rw [right,Word.right,floor_head,← read_tail]
  exact List.map_drop

@[simp] theorem read_frame (L : List Tape) : read (frame L) = Word.frame (L.map read) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change read (pair x (frame L)) = _
    rw [read_pair,ih]; rfl

theorem read_parseN (n : ℕ) (w : Tape) :
    Word.parseN n (read w) = (parseN n w).map read := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      change Word.left (read (x::w)) :: Word.parseN n (Word.right (read (x::w))) = _
      rw [← read_right,ih,← read_left]; rfl

@[simp] theorem read_parse (w : Tape) : Word.parse (read w) = w.parse.map read := by
  rw [Word.parse,parse,read_parseN]
  simp [read]

theorem read_lt (x y : Tape) : read x < read y ↔ x < y := by
  induction x generalizing y with
  | nil => cases y <;> simp [read]
  | cons x xs ih =>
    cases y with
    | nil => simp [read]
    | cons y ys =>
      change (x:ℝ)::read xs < (y:ℝ)::read ys ↔ _
      simp [List.cons_lt_cons_iff,ih]

theorem read_le (x y : Tape) : read x ≤ read y ↔ x ≤ y := by
  simpa only [not_lt] using not_congr (read_lt y x)

theorem read_sort (L : List Tape) :
    (sort L).map read = (L.map read).toFinset.sort (· ≤ ·) := by
  have eq := Finset.map_sort (⟨read,read_inj⟩ : Tape ↪ Word) L.toFinset (· ≤ ·) (· ≤ ·)
    (fun x _ y _ => (read_le x y).symm)
  rw [map_eq_image] at eq
  have m : (L.map read).toFinset = L.toFinset.image read := by ext; simp
  rw [m]
  exact eq

theorem read_flatten (L : List Tape) : read L.flatten = (L.map read).flatten :=
  List.map_flatten

theorem read_sum (L : List Tape) :
    ((L.map head).sum:ℝ) = ((L.map read).map Word.head).sum := by
  simp [Rat.cast_list_sum,Function.comp_def]

theorem read_index (L : List Tape) (n : ℕ) :
    read (L[n]?.getD []) = ((L.map read)[n]?).getD [] := by
  rw [List.getElem?_map]
  cases L[n]? <;> rfl

theorem read_apply (o : Op) (w : Tape) :
    read (apply o w) = o.eval (read w) := by
  have cell (q : ℚ) : read [q] = [↑q] := rfl
  have wrap (v : Tape) : read (0::v) = 0::read v := by simp [read]
  cases o <;> simp only [apply,Op.eval,← read_left,← read_right,read_bool,read_nat,cell,wrap,
    read_inj.eq_iff,read_le,read_parse,read_append,read_frame,read_sort,Word.table,Word.unpack,
    read_tail,read_flatten,read_index,floor_head,List.length_map,Codec.enc_list,
    Rat.cast_add,Rat.cast_mul,Rat.cast_neg,Rat.cast_inv,read_head,read_sum]
  all_goals first | rfl | (simp [Function.comp_def]; rfl)

end
end Tape
end Lemmata.PerfectComm.StabGen.Time
