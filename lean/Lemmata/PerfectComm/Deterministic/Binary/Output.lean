module

public import Lemmata.PerfectComm.Deterministic.Binary.Input

@[expose] public section

/-! Output consists of binary natural numbers only. Recovering the
canonical formulation packet from them is lossless. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Word Codec Tape enc output)
noncomputable section

def NaturalWord (w : Word) : Prop := ∀ v ∈ w, ∃ n : ℕ, v = n

theorem NaturalWord.pair {x y : Word} (h : NaturalWord x) (k : NaturalWord y) :
    NaturalWord (Word.pair x y) := by
  intro v m
  rcases List.mem_cons.mp m with rfl|e
  · exact ⟨_,rfl⟩
  · rcases List.mem_append.mp e with l|r
    · exact h v l
    · exact k v r

theorem NaturalWord.frame {L : List Word} (h : ∀ w ∈ L, NaturalWord w) :
    NaturalWord (Word.frame L) := by
  induction L with
  | nil => exact fun _ e => nomatch e
  | cons w t ih =>
    exact (h w (List.mem_cons_self ..)).pair (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

class Integral (α : Type) [Codec α] : Prop where
  integral : ∀ x : α, NaturalWord (enc x)

namespace Integral

variable {α β : Type} [Codec α] [Codec β] [Integral α] [Integral β]

instance : Integral ℕ := ⟨fun n _ m => ⟨n,List.mem_singleton.mp m⟩⟩
instance : Integral Bool where
  integral x := by
    intro v h
    cases x
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩

instance {n : ℕ} : Integral (Fin n) := ⟨fun x => integral x.val⟩

instance : Integral (α × β) := ⟨fun x => (integral x.1).pair (integral x.2)⟩

instance : Integral (Option α) where
  integral x := by
    intro v m
    cases x with
    | none => exact nomatch m
    | some a =>
      rcases List.mem_cons.mp m with rfl|l
      · exact ⟨0,by simp⟩
      · exact integral a v l

instance : Integral (List α) where
  integral L := by
    rw [Codec.enc_list]
    apply NaturalWord.frame
    intro v m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact integral x

instance : Integral (Finset α) where
  integral L := by
    rw [Codec.enc_set,Word.table]
    apply NaturalWord.frame
    intro w m
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp m)
    exact integral x

instance [Fintype α] : Integral (α → β) := ⟨fun g => integral (Time.tab g)⟩

end Integral

variable {n : ℕ}

def printRows (Q : LP.System (Fin n)) : List ℕ := (output Q).map fun x => ⌊x⌋₊

theorem recover (Q : LP.System (Fin n)) : (printRows Q).map Nat.cast = output Q := by
  have int : NaturalWord (output Q) := Integral.integral (Time.packet Q)
  rw [printRows,List.map_map]
  apply Eq.trans _ (List.map_id (l:=output Q))
  apply List.map_congr_left
  intro x m
  obtain ⟨k,rfl⟩ := int x m
  simp

theorem print_injective : Function.Injective (printRows (n:=n)) := by
  intro Q R h
  exact Time.output_injective (by rw [← recover Q,← recover R,h])

def document (Q : LP.System (Fin n)) : Cell := pack (printRows Q)

theorem document_injective : Function.Injective (document (n:=n)) :=
  Wire.inj.comp print_injective

theorem stream_injective : Function.Injective (fun Q : LP.System (Fin n) => (document Q).bits) :=
  Cell.bits_inj.comp document_injective

end

def toNumbers (v : Tape) := v.map fun q => ⌊q⌋₊

theorem emit {n : ℕ} {Q : LP.System (Fin n)} {v : Tape}
    (h : v.read = output Q) : toNumbers v = printRows Q := by
  simp [printRows,← h,Tape.read,toNumbers,Function.comp_def,Tape.cast_floor]

theorem Can.toNumbers {I : Type} {s : Scope I} {A : I → Tape} (h : Can s A) :
    Can s (fun i => Binary.toNumbers (A i)) := by
  apply h.map
  intro J t f r y k _
  exact k.qfloor

end Lemmata.PerfectComm.StabGen.Binary
