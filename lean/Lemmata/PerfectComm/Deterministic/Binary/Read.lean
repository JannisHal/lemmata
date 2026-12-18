module

public import Lemmata.PerfectComm.Deterministic.Binary.Output

@[expose] public section

/-! Executable parsing of the prefix code, Boolean matrix and binary
naturals. These are left inverses on valid inputs. The choice of
defaults on malformed strings is immaterial. -/

namespace Lemmata.PerfectComm.StabGen.Binary.Decode
open StabGen.Time (Word Codec enc)

def prefixCell : ℕ → List Bool → Cell × List Bool
  | 0,_ | _,[] => (.nil,[])
  | _+1,false::t => (.nil,t)
  | k+1,true::t =>
    let (a,t') := prefixCell k t
    let (b,t'') := prefixCell k t'
    (.node a b,t'')

theorem read_prefix (x : Cell) (v : List Bool) (k : ℕ) (h : x.len ≤ k) :
    prefixCell k (x.bits ++ v) = (x,v) := by
  induction x generalizing v k with
  | nil => cases k <;> simp_all [Cell.len,Cell.bits,prefixCell]
  | node a b ha hb =>
    simp only [Cell.len] at h
    cases k with
    | zero => omega
    | succ k =>
      simp only [Cell.bits,List.cons_append,List.append_assoc,prefixCell,
        ha _ k (by omega),hb _ k (by omega)]

def cell (v : List Bool) : Cell := (prefixCell v.length v).1

@[simp] theorem cell_bits (x : Cell) : cell x.bits = x := by
  have := read_prefix x [] x.bits.length (by simp)
  simp only [List.append_nil] at this
  rw [cell,this]

def items {α : Type} (f : Cell → α) : Cell → List α
  | .nil => []
  | .node a t => f a :: items f t

theorem items_pack {α : Type} [Wire α] {f : Cell → α} (h : ∀ a : α, f (pack a) = a)
    (l : List α) : items f (pack l) = l := by
  induction l <;> simp [items,pack_nil,pack_cons, *]

def bits : Cell → List Bool := items Cell.flag

@[simp] theorem bits_pack (l : List Bool) : bits (pack l) = l :=
  items_pack (fun a => by cases a <;> rfl) l

def input (v : List Bool) : Matrix := items bits (cell v)
def numbers (v : List Bool) : List ℕ := items (fun x => value (bits x)) (cell v)

@[simp] theorem input_pack (m : Matrix) : input (pack m).bits = m := by
  rw [input,cell_bits,items_pack bits_pack]

@[simp] theorem numbers_pack (t : List ℕ) : numbers (pack t).bits = t := by
  rw [numbers,cell_bits]
  exact items_pack (fun a => by rw [pack_nat,bits_pack,value_bits]) t

def left (t : List ℕ) : List ℕ := t.tail.take (t.headD 0)
def right (t : List ℕ) : List ℕ := t.tail.drop (t.headD 0)
def frames : ℕ → List ℕ → List (List ℕ)
  | 0,_ | _,[] => []
  | k+1,x::t => left (x::t) :: frames k (right (x::t))

def parts (t : List ℕ) := frames t.length t

noncomputable def nums (w : Word) : List ℕ := w.map fun x => ⌊x⌋₊

@[simp] theorem left_nums (x y : Word) :
    left (nums (Word.pair x y)) = nums x := by
  simp only [nums,Word.pair,left,List.map_cons,List.map_append,List.tail_cons,
    List.headD_cons,Nat.floor_natCast]
  rw [← List.length_map (fun v : ℝ => ⌊v⌋₊) (as:=x),List.take_left]

@[simp] theorem right_nums (x y : Word) :
    right (nums (Word.pair x y)) = nums y := by
  simp only [nums,Word.pair,right,List.map_cons,List.map_append,List.tail_cons,
    List.headD_cons,Nat.floor_natCast]
  rw [← List.length_map (fun v : ℝ => ⌊v⌋₊) (as:=x),List.drop_left]

theorem frames_nums (w : List Word) (k : ℕ) (h : w.length ≤ k) :
    frames k (nums (Word.frame w)) = w.map nums := by
  induction w generalizing k with
  | nil => cases k <;> rfl
  | cons x w ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      change left (nums (Word.pair x (Word.frame w))) ::
        frames k (right (nums (Word.pair x (Word.frame w)))) = _
      rw [left_nums,right_nums,ih k (by simpa using h),List.map_cons]

theorem parts_nums (w : List Word) : parts (nums (Word.frame w)) = w.map nums :=
  frames_nums w _ (by simpa [nums] using Word.frame_ge w)

end Lemmata.PerfectComm.StabGen.Binary.Decode
