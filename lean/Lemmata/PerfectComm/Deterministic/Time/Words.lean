module

public import Lemmata.PerfectComm.Deterministic.Time.Bits

@[expose] public section

/-! A word is a finite list of scalar cells. Pairing prefixes the left
part by its length. Lists use the same length-delimited frames, and
finite sets are stored as sorted duplicate-free lists of element codes.
The tag of each cell is known to the program. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

abbrev Word := List ℝ

namespace Word

def pair (x y : Word) : Word := (x.length:ℝ) :: (x ++ y)
def frame (L : List Word) : Word := L.foldr pair []
def table (S : Finset Word) : Word := frame (S.sort (· ≤ ·))

def head (w : Word) : ℝ := w.headD 0
def left (w : Word) : Word := w.tail.take ⌊head w⌋₊
def right (w : Word) : Word := w.tail.drop ⌊head w⌋₊

@[simp] theorem head_one (x : ℝ) : head [x] = x := rfl
@[simp] theorem pair_len (x y : Word) : (pair x y).length = x.length+y.length+1 := by simp [pair]
@[simp] theorem left_pair (x y : Word) : left (pair x y) = x := by simp [left,head,pair]
@[simp] theorem right_pair (x y : Word) : right (pair x y) = y := by simp [right,head,pair]

theorem pair_inj {x y x' y' : Word} (h : pair x y = pair x' y') : x = x' ∧ y = y' :=
  ⟨by simpa using congrArg left h,by simpa using congrArg right h⟩

@[simp] theorem frame_nil : frame [] = [] := rfl
@[simp] theorem frame_cons (x : Word) (L : List Word) : frame (x::L) = pair x (frame L) := rfl

def parseN : ℕ → Word → List Word
  | 0,_ => []
  | _+1,[] => []
  | n+1,x::w => left (x::w) :: parseN n (right (x::w))

def parse (w : Word) := parseN w.length w
def unpack (w : Word) := (parse w).toFinset

theorem frame_ge (L : List Word) : L.length ≤ (frame L).length := by
  induction L with
  | nil => exact le_rfl
  | cons x L ih => rw [List.length_cons,frame_cons,pair_len]; omega

theorem parseN_frame {n : ℕ} (L : List Word) (le : L.length ≤ n) : parseN n (frame L) = L := by
  induction L generalizing n with
  | nil => cases n <;> rfl
  | cons x L ih =>
    cases n with
    | zero => simp at le
    | succ n =>
      change left (pair x (frame L)) :: parseN n (right (pair x (frame L))) = _
      rw [left_pair,right_pair,ih (by simpa using le)]

@[simp] theorem parse_frame (L : List Word) : parse (frame L) = L := parseN_frame L (frame_ge L)

@[simp] theorem unpack_table (S : Finset Word) : unpack (table S) = S := by
  rw [unpack,table,parse_frame,sort_toFinset]

theorem frame_inj : Function.Injective frame := fun _ _ h => by simpa using congrArg parse h
theorem table_inj : Function.Injective table := fun _ _ h => by simpa using congrArg unpack h

end Word

class Codec (α : Type) where
  enc : α → Word
  inj : Function.Injective enc

export Codec (enc)

namespace Codec
variable {α β : Type} [Codec α] [Codec β]

instance : Codec ℝ := ⟨fun x => [x],fun _ _ h => (List.cons.inj h).1⟩
instance : Codec ℕ := ⟨fun n => [n],fun _ _ h => Nat.cast_injective (R:=ℝ) (List.cons.inj h).1⟩
instance : Codec Bool where
  enc b := [if b then 1 else 0]
  inj := by intro x y; cases x <;> cases y <;> simp
instance : Codec Unit := ⟨fun _ => [],fun _ _ _ => Subsingleton.elim _ _⟩
instance {n : ℕ} : Codec (Fin n) := ⟨fun x => enc x.val,fun _ _ h => Fin.ext (inj h)⟩
instance {p : α → Prop} : Codec (Subtype p) := ⟨fun x => enc x.val,fun _ _ h => Subtype.ext (inj h)⟩
instance : Codec (Lex α) := ⟨fun x => enc (ofLex x),fun _ _ h => ofLex.injective (inj h)⟩
instance : Codec (α × β) where
  enc t := Word.pair (enc t.1) (enc t.2)
  inj := fun _ _ h => Prod.ext (inj (Word.pair_inj h).1) (inj (Word.pair_inj h).2)
instance : Codec (Option α) where
  enc x := match x with | none => [] | some y => 0 :: enc y
  inj := by
    intro x y; cases x <;> cases y <;> simp
    exact fun e => inj e
instance : Codec (List α) where
  enc L := Word.frame (L.map enc)
  inj := fun _ _ h => List.map_injective_iff.mpr inj (Word.frame_inj h)
instance : Codec (Finset α) where
  enc S := Word.table (S.image enc)
  inj := fun _ _ h => (Finset.image_injective inj) (Word.table_inj h)

@[simp] theorem enc_nat (n : ℕ) : enc n = [(n:ℝ)] := rfl
@[simp] theorem enc_real (x : ℝ) : enc x = [x] := rfl
@[simp] theorem enc_bool (b : Bool) : enc b = [if b then (1:ℝ) else 0] := rfl
@[simp] theorem enc_pair (x : α) (y : β) : enc (x,y) = Word.pair (enc x) (enc y) := rfl
theorem enc_set (S : Finset α) : enc S = Word.table (S.image enc) := rfl
theorem enc_list (L : List α) : enc L = Word.frame (L.map enc) := rfl
@[simp] theorem unpack_set (S : Finset α) : Word.unpack (enc S) = S.image enc := Word.unpack_table _
@[simp] theorem parse_list (L : List α) : Word.parse (enc L) = L.map enc := Word.parse_frame _

end Codec

def Fits (w : Word) (n : ℕ) : Prop := w.length ≤ n ∧ ∀ x ∈ w, Bits x n
abbrev Size {α : Type} [Codec α] (x : α) (n : ℕ) := Fits (enc x) n

namespace Fits
variable {x y : Word} {L : List Word} {S : Finset Word} {n a b : ℕ}

theorem mono (h : Fits x a) (le : a ≤ b) : Fits x b :=
  ⟨h.1.trans le,fun t ht => (h.2 t ht).mono le⟩

theorem nil (n : ℕ) : Fits [] n := ⟨Nat.zero_le _,by simp⟩

theorem cell {r : ℝ} (h : Bits r n) (p : 0 < n) : Fits [r] n :=
  ⟨p,fun _ hx => (List.mem_singleton.mp hx).symm ▸ h⟩

theorem of_cell {r : ℝ} (h : Fits [r] n) : Bits r n := h.2 _ (List.mem_singleton.mpr rfl)

theorem pair (h : Fits x a) (g : Fits y b) : Fits (Word.pair x y) (a+b+1) := by
  refine ⟨by rw [Word.pair_len]; exact Nat.add_le_add_right (Nat.add_le_add h.1 g.1) _,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | m
  · exact (Bits.nat_small _).mono (h.1.trans (by omega))
  · rcases List.mem_append.mp m with l | r
    · exact (h.2 t l).mono (by omega)
    · exact (g.2 t r).mono (by omega)

theorem split (h : Fits (Word.pair x y) n) : Fits x n ∧ Fits y n := by
  have le := h.1
  rw [Word.pair_len] at le
  exact ⟨⟨by omega,fun t ht => h.2 t (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl ht))))⟩,
    ⟨by omega,fun t ht => h.2 t (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr ht))))⟩⟩

theorem frame (h : ∀ t ∈ L, Fits t n) : Fits (Word.frame L) (L.length*(n+1)) := by
  induction L with
  | nil => exact nil _
  | cons x L ih =>
    have prev := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ((h x (List.mem_cons_self ..)).pair prev).mono (by rw [List.length_cons, Nat.add_mul]; omega)

theorem table (h : ∀ t ∈ S, Fits t n) : Fits (Word.table S) (S.card*(n+1)) := by
  simpa only [Word.table,Finset.length_sort] using
    frame (L:=S.sort (· ≤ ·)) (n:=n) (fun t ht => h t (Finset.mem_sort _ |>.mp ht))

theorem mem_frame (h : Fits (Word.frame L) n) (hx : x ∈ L) : Fits x n := by
  induction L with
  | nil => contradiction
  | cons y L ih =>
    rcases List.mem_cons.mp hx with rfl | later
    · exact h.split.1
    · exact ih h.split.2 later

theorem mem_table (h : Fits (Word.table S) n) (hx : x ∈ S) : Fits x n :=
  h.mem_frame ((Finset.mem_sort _).mpr hx)

end Fits

end Lemmata.PerfectComm.StabGen.Time
