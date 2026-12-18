module

public import Lemmata.PerfectComm.Deterministic.Binary.Simulate
public import Lemmata.PerfectComm.Deterministic.Time.BinaryInput

@[expose] public section

/-! The binary input is a list of the rows of the Boolean adjacency
matrix. Its dimension is read from the list. Conversion to the rational
interpreter's ordered-edge format is part of the simulated program. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open StabGen.Time (Tape)
abbrev Matrix := List (List Bool)

def matrix (n : ℕ) (adj : Fin n → Fin n → Bool) : Matrix :=
  List.ofFn (fun x => List.ofFn (adj x))

def entry (m : Matrix) (x y : ℕ) : Bool := ((m[x]?.getD [])[y]?).getD false

def edge (m : Matrix) (x y : ℕ) : List Tape :=
  if entry m x y then [Tape.pair (Tape.nat x) (Tape.nat y)] else []

def row (m : Matrix) (x : ℕ) : List Tape :=
  ((List.range m.length).map (edge m x)).flatten

def table (m : Matrix) : List Tape := ((List.range m.length).map (row m)).flatten

def convert (m : Matrix) : Tape := Tape.pair (Tape.nat m.length) (Tape.frame (Tape.sort (table m)))

@[simp] theorem matrix_length {n : ℕ} (adj : Fin n → Fin n → Bool) :
    (matrix n adj).length = n := List.length_ofFn

theorem matrix_entry {n : ℕ} (adj : Fin n → Fin n → Bool) (x y : Fin n) :
    entry (matrix n adj) x.val y.val = adj x y := by
  simp [entry,matrix,x.isLt,y.isLt]

theorem matrix_size {n : ℕ} (adj : Fin n → Fin n → Bool) :
    size (matrix n adj) ≤ 1+n*(1+n*(3+1)+1) := by
  have sm : ∀ l ∈ matrix n adj, size l ≤ 1+n*(3+1) := by
    intro l mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    have := size_list (L:=List.ofFn (adj i)) (b:=3) (fun _ _ => size_bool _)
    simpa using this
  simpa only [matrix_length] using size_list sm

theorem table_mem (m : Matrix) (u : Tape) :
    u ∈ table m ↔ ∃ x < m.length, ∃ y < m.length,
      entry m x y = true ∧ Tape.pair (Tape.nat x) (Tape.nat y) = u := by
  have e (p : ℕ → List Tape) :
      u ∈ ((List.range m.length).map p).flatten ↔ ∃ x < m.length, u ∈ p x := by
    simp
  rw [table,e]
  simp only [row,e]
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    refine ⟨x,hx,y,hy,?_⟩
    unfold edge at e
    split at e
    next t => exact ⟨t,(List.mem_singleton.mp e).symm⟩
    next => contradiction
  · rintro ⟨x,hx,y,hy,b,rfl⟩
    exact ⟨x,hx,y,hy,by simp [edge,b]⟩

theorem convert_eq {n : ℕ} (adj : Fin n → Fin n → Bool) :
    convert (matrix n adj) = Tape.adjacency n adj := by
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun t => adj t.1 t.2)
  let L := E.image (fun t => Tape.pair (Tape.nat t.1.val) (Tape.nat t.2.val))
  have eq : (table (matrix n adj)).toFinset = L := by
    ext x
    rw [List.mem_toFinset,table_mem,matrix_length]
    constructor
    · rintro ⟨a,ha,b,hb,m,rfl⟩
      have e : adj ⟨a,ha⟩ ⟨b,hb⟩ = true := (matrix_entry adj ⟨a,ha⟩ ⟨b,hb⟩).symm.trans m
      exact Finset.mem_image.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩
    · intro m
      obtain ⟨⟨a,b⟩,e,rfl⟩ := Finset.mem_image.mp m
      exact ⟨a.val,a.isLt,b.val,b.isLt,(matrix_entry adj a b).trans (Finset.mem_filter.mp e).2,rfl⟩
  rw [convert,matrix_length,Tape.sort,eq]
  rfl

theorem Can.convert {m : I → Matrix} (h : Can s m) :
    Can s (fun i => Binary.convert (m i)) := by
  have R := h.nlength.range h.length
  have T : Can s (fun i => table (m i)) := by
    apply Can.flatten
    apply R.map
    intro J t f r x k _
    apply Can.flatten
    apply (R.pull r).map
    intro K w u d y b _
    have a := k.pull d
    have v := ((h.pull (d.trans r)).getD a (nil _ _)).getD b (fixed _ false)
    exact v.ite (a.natTape.pairTape b.natTape).single (nil _ _)
  exact h.nlength.natTape.pairTape T.sort.frame

end Lemmata.PerfectComm.StabGen.Binary
