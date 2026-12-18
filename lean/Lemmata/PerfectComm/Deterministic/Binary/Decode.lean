module

public import Lemmata.PerfectComm.Deterministic.Binary.Read

@[expose] public section

/-! A reader on finite data. In particular the entire printed
formulation can be recovered with no access to the graph or to the
generator's state. The order n fixes the type of the vertex labels. -/

namespace Lemmata.PerfectComm.StabGen.Binary.Decode
open StabGen.Time (Word Codec enc)

class Read (α : Type) where
  read : List ℕ → α

export Read (read)

variable {α β : Type} {n : ℕ}

instance : Read ℕ := ⟨fun w => w.headD 0⟩
instance : Read Bool := ⟨fun w => w.headD 0 == 1⟩
instance [NeZero n] : Read (Fin n) := ⟨fun w => Fin.ofNat n (read w)⟩
instance [Read α] : Read (Option α) := ⟨fun w =>
  match w with
  | [] => none
  | _::s => some (read s)⟩
instance [Read α] [Read β] : Read (α × β) := ⟨fun w => (read (left w),read (right w))⟩
instance [Read α] : Read (List α) := ⟨fun w => (parts w).map read⟩
instance [Read α] [DecidableEq α] : Read (Finset α) :=
  ⟨fun w => ((parts w).map read).toFinset⟩

class Valid (α : Type) [Codec α] [Read α] : Prop where
  roundtrip : ∀ a : α, read (nums (enc a)) = a

export Valid (roundtrip)

instance : Valid ℕ where
  roundtrip x := by change (nums [(x:ℝ)]).headD 0 = x; simp [nums]

instance : Valid Bool where
  roundtrip x := by
    change ((nums [if x then (1:ℝ) else 0]).headD 0 == 1) = x
    cases x <;> simp [nums]

instance [NeZero n] : Valid (Fin n) where
  roundtrip x := by
    change Fin.ofNat n (read (nums (enc x.val))) = x
    rw [roundtrip,Fin.ofNat_val_eq_self]

variable [Codec α] [Read α] [Valid α] [Codec β] [Read β] [Valid β]

instance : Valid (Option α) where
  roundtrip x := by
    cases x with
    | none => rfl
    | some a => exact congrArg some (roundtrip a)

instance : Valid (α × β) where
  roundtrip x := by
    change (read (left (nums (Word.pair (enc x.1) (enc x.2)))),
      read (right (nums (Word.pair (enc x.1) (enc x.2))))) = x
    rw [left_nums,right_nums,roundtrip,roundtrip]

instance : Valid (List α) where
  roundtrip x := by
    change (parts (nums (Word.frame (x.map enc)))).map read = x
    simp [parts_nums,List.map_map,Function.comp_def,roundtrip]

instance [DecidableEq α] : Valid (Finset α) where
  roundtrip x := by
    let l := (x.image enc).sort (· ≤ ·)
    change ((parts (nums (Word.frame l))).map read).toFinset = x
    rw [parts_nums,List.map_map]
    ext a
    simp only [List.mem_toFinset,List.mem_map,l,Finset.mem_sort,Finset.mem_image,Function.comp_apply]
    constructor
    · rintro ⟨_,⟨b,h,rfl⟩,eq⟩
      rw [roundtrip] at eq
      exact eq ▸ h
    · exact fun h => ⟨enc a,⟨a,h,rfl⟩,roundtrip a⟩

/-- The vertex readout is printed as the table of (vertex,column)
pairs. The scale equation is printed as a column and the integer 1. -/
abbrev Packet (n : ℕ) :=
  Finset (LP.Col (Fin n)) × (LP.Col (Fin n) × ℕ) ×
    Finset (Fin n × LP.Col (Fin n)) × LP.System (Fin n)

set_option synthInstance.maxSize 4096

def decode (n : ℕ) [NeZero n] (bits : List Bool) : Packet n := read (numbers bits)

noncomputable def packet (Q : LP.System (Fin n)) : Packet n :=
  (LP.columns Q,(LP.root none,1),Time.tab (fun i => LP.root (some i)),Q)

theorem document_ok [NeZero n] (Q : LP.System (Fin n)) :
    decode n (document Q).bits = packet Q := by
  rw [decode,document,numbers_pack]
  exact roundtrip (packet Q)

/-- A version for callers with no type-class hypotheses. The problem
assumes a positive order. Malformed strings have unspecified semantics. -/
def restore (n : ℕ) (v : List Bool) : Option (Packet n) :=
  if h : n = 0 then none else
    let _ : NeZero n := ⟨h⟩
    some (decode n v)

theorem restore_ok (pos : 0 < n) (Q : LP.System (Fin n)) :
    restore n (document Q).bits = some (packet Q) := by
  let _ : NeZero n := ⟨pos.ne'⟩
  rw [restore,dite_eq_right pos.ne']
  exact congrArg some (document_ok Q)

end Lemmata.PerfectComm.StabGen.Binary.Decode
