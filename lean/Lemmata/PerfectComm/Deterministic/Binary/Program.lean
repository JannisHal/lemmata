module

public import Lemmata.PerfectComm.Deterministic.Binary.Output
public import Lemmata.PerfectComm.Deterministic.Sharp.Generator

@[expose] public section

/-! A binary program, including matrix input and natural-number output.
The graph and its perfection proof index the correctness statement.
The program receives only the bits of the Boolean matrix. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget Tape)
open Lemmata.PerfectComm (Perfect)
noncomputable section

structure Instance where
  n : ℕ
  G : SimpleGraph (Fin n)
  adj : Fin n → Fin n → Bool
  pos : 0 < n
  pg : Perfect G
  spec : ∀ i j, adj i j = true ↔ G.Adj i j

instance (i : Instance) : NeZero i.n := ⟨i.pos.ne'⟩

def dimensions : World Instance where
  scale i := rowscale i.n
  positive i := (digits_pos i.n).trans_le (Time.length_le _)
  input _ := []
  bounded := ⟨0,fun _ => Time.Fits.nil _⟩

theorem small_order : Small dimensions Instance.n :=
  ⟨1,fun i => (below i.n).le.trans (Nat.pow_le_pow_right (by decide)
    (by rw [one_mul]; exact Time.length_le _))⟩

def input : Scope Instance where
  base := dimensions
  input i := pack (matrix i.n i.adj)
  bounded := by
    have one := Small.const dimensions 1
    have row := (one.add (small_order.mul (Small.const _ (3+1)))).add one
    exact (one.add (small_order.mul row)).mono (fun i => matrix_size i.adj)

theorem matrix_input : Can input (fun i => matrix i.n i.adj) :=
  (source input).cast (fun _ => rfl)

theorem known_graph : Can input (fun i => Tape.adjacency i.n i.adj) :=
  matrix_input.convert.congr (fun _ => convert_eq _)

theorem program : Can input (fun i => printRows (Sharp.formulation i.G)) := by
  obtain ⟨p,c,h⟩ := Time.preciseProgram
  have compute (i : Instance) :=
    (h i.n i.G i.pg).execute _ (Tape.read_adjacency i.G i.adj i.spec)
  have size : Small input.base (fun i => (p.execute (Tape.adjacency i.n i.adj)).2) :=
    ⟨c,fun i => (compute i).2⟩
  exact (known_graph.simulate p size).toNumbers.congr (fun i => emit (compute i).1)

end
end Lemmata.PerfectComm.StabGen.Binary
