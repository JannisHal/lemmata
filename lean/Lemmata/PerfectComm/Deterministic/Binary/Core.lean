module

public import Lemmata.PerfectComm.Deterministic.Time.Budget
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! A binary language with no arithmetic, list or table primitives.
A tree has a prefix code with one bit per node. The interpreter charges
for reading the input and materializing the output at every operation.
Its only repetition is a structural fold on the right spine of a tree. -/

namespace Lemmata.PerfectComm.StabGen.Binary

inductive Cell where
  | nil
  | node (x y : Cell)
deriving DecidableEq, Repr

namespace Cell

def len : Cell → ℕ
  | .nil => 1
  | .node x y => x.len + y.len + 1

def bits : Cell → List Bool
  | .nil => [false]
  | .node x y => true :: (x.bits ++ y.bits)

@[simp] theorem length_bits (x : Cell) : x.bits.length = x.len := by
  induction x <;> simp [bits,len, *]

theorem uniquePrefix (x y : Cell) (a b : List Bool) :
    x.bits ++ a = y.bits ++ b → x = y ∧ a = b := by
  induction x generalizing y a b with
  | nil => cases y <;> simp [bits]
  | node u v left right =>
    cases y with
    | nil => simp [bits]
    | node p q =>
      simp only [bits,List.cons_append,List.append_assoc,List.cons.injEq,true_and]
      intro h
      obtain ⟨rfl,h₁⟩ := left p (v.bits ++ a) (q.bits ++ b) h
      obtain ⟨rfl,rfl⟩ := right q a b h₁
      exact ⟨rfl,rfl⟩

theorem bits_inj : Function.Injective bits :=
  fun x y h => (uniquePrefix x y [] [] (by simpa using h)).1

def left : Cell → Cell
  | .nil => .nil
  | .node x _ => x

def right : Cell → Cell
  | .nil => .nil
  | .node _ y => y

def flag : Cell → Bool
  | .nil => false
  | .node _ _ => true

end Cell

abbrev Result := Cell × ℕ

inductive BitProg where
  | lit (c : Cell)
  | input
  | left
  | right
  | seq (p q : BitProg)
  | pair (p q : BitProg)
  | cond (test yes no : BitProg)
  | fold (body : BitProg)
deriving Repr

def pay (x y : Cell) (w : ℕ) : Result := (y,w+x.len+y.len+1)

def sweep (f : Cell → Result) (e z : Cell) : Cell → Result
  | .nil => (z,z.len+1)
  | .node h t =>
    let r := sweep f e z t
    let v := f (.node e (.node h r.1))
    (v.1,r.2+v.2+1)

theorem sweep_nil (f : Cell → Result) (e z : Cell) :
    sweep f e z .nil = (z,z.len+1) := rfl

theorem sweep_node (f : Cell → Result) (e z h t : Cell) :
    sweep f e z (.node h t) =
      let r := sweep f e z t
      let v := f (.node e (.node h r.1))
      (v.1,r.2+v.2+1) := rfl

def BitProg.execute : BitProg → Cell → Result
  | .lit c => fun x => pay x c 0
  | .input => fun x => pay x x 0
  | .left => fun x => pay x x.left 0
  | .right => fun x => pay x x.right 0
  | .seq p q => fun x =>
    let r := p.execute x
    let v := q.execute r.1
    pay x v.1 (r.2+v.2)
  | .pair p q => fun x =>
    let r := p.execute x
    let v := q.execute x
    pay x (.node r.1 v.1) (r.2+v.2)
  | .cond p q r => fun x =>
    let t := p.execute x
    let v := if t.1.flag then q.execute x else r.execute x
    pay x v.1 (t.2+v.2)
  | .fold p => fun x =>
    let v := sweep p.execute x.left x.right.right x.right.left
    pay x v.1 v.2

theorem BitProg.charged (p : BitProg) (x : Cell) :
    x.len + (p.execute x).1.len + 1 ≤ (p.execute x).2 := by
  cases p <;> simp only [execute,pay] <;> omega

class Wire (α : Type) where
  pack : α → Cell
  inj : Function.Injective pack

export Wire (pack)

variable {α β : Type} [Wire α] [Wire β]

def size (x : α) : ℕ := (pack x).len

theorem pack_inj {x y : α} : pack x = pack y ↔ x = y := Wire.inj.eq_iff

instance : Wire Cell := ⟨id,Function.injective_id⟩
instance : Wire Unit := ⟨fun _ => .nil,fun _ _ _ => Subsingleton.elim ..⟩
instance : Wire Bool where
  pack b := if b then .node .nil .nil else .nil
  inj := by intro x y; cases x <;> cases y <;> simp

instance : Wire (α × β) where
  pack t := .node (pack t.1) (pack t.2)
  inj := by rintro ⟨x,y⟩ ⟨u,v⟩; simp [pack_inj]

def packList : List α → Cell
  | [] => .nil
  | x::xs => .node (pack x) (packList xs)

instance : Wire (List α) where
  pack := packList
  inj := by
    intro x y
    induction x generalizing y with
    | nil => cases y <;> simp [packList]
    | cons h t ih =>
      cases y with
      | nil => simp [packList]
      | cons a b =>
        simp only [packList,Cell.node.injEq,pack_inj,List.cons.injEq]
        exact fun e => ⟨e.1,ih e.2⟩

@[simp] theorem pack_cell (x : Cell) : pack x = x := rfl
@[simp] theorem pack_flag (x : Bool) : (pack x).flag = x := by cases x <;> rfl
@[simp] theorem pack_pair (x : α) (y : β) : pack (x,y) = .node (pack x) (pack y) := rfl
@[simp] theorem pack_nil : pack ([] : List α) = .nil := rfl
@[simp] theorem pack_cons (x : α) (L : List α) : pack (x::L) = .node (pack x) (pack L) := rfl

@[simp] theorem size_cell (x : Cell) : size x = x.len := rfl
@[simp] theorem size_pair (x : α) (y : β) : size (x,y) = size x + size y + 1 := rfl
@[simp] theorem size_nil : size ([] : List α) = 1 := rfl
@[simp] theorem size_cons (x : α) (L : List α) : size (x::L) = size x + size L + 1 := rfl
theorem size_bool (b : Bool) : size b ≤ 3 := by cases b <;> decide

theorem length_le_size (L : List α) : L.length ≤ size L := by
  induction L with
  | nil => simp
  | cons h t ih => rw [List.length_cons,size_cons]; omega

theorem size_mem {x : α} {L : List α} (e : x ∈ L) : size x ≤ size L := by
  induction L with
  | nil => simp at e
  | cons h t ih =>
    rw [size_cons]
    rcases List.mem_cons.mp e with rfl|e
    · omega
    · have := ih e; omega

theorem size_list {b : ℕ} {L : List α} (h : ∀ x ∈ L, size x ≤ b) :
    size L ≤ 1 + L.length*(b+1) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have := ih (fun t m => h _ (List.mem_cons_of_mem _ m))
    have := h x (List.mem_cons_self ..)
    rw [size_cons,List.length_cons,Nat.succ_mul]
    omega

end Lemmata.PerfectComm.StabGen.Binary
