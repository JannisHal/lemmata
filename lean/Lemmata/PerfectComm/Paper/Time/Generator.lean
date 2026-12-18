module

public import Lemmata.PerfectComm.Paper.Time.Tests
public import Lemmata.PerfectComm.Deterministic.Main

@[expose] public section

/-! Compile both size regimes of the paper's deterministic protocol to sparse linear systems. -/
noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm.Iterated hiding width
open Paper

variable {I J : Type} {s : World I} {t : World J} {f : J → I}
  {a b k n m : I → ℕ} {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
  {G : ∀ i, SimpleGraph (α i)} {U V X Y D : ∀ i, Finset (α i)}
  {L : ∀ i, Finset (Finset (α i))} {μ ν : ∀ i, α i → ℝ} {r q : I → ℝ}
  {e : I → Bool} {l : ∀ i, Logbook (α i)} {R : ∀ i, α i → Finset ℕ}
  {C : I → Slot} {P : I → Plan}

open Lemmata.PerfectComm (digits Perfect)
open Paper.Schedule (progress Profile)
variable {u d j : I → ℕ}
open Paper (width sparsity)
open Paper.Det (Final)
variable {ρ : ∀ i, Paper.Report (α i)}

variable [∀ i, Nonempty (α i)]

theorem Access.paperGenerate (g : Access s G) (pg : ∀ i, Perfect (G i))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i))) :
    Prepared s (fun i => Final.generate (G i)) := by
  have few : Few s (fun i => Final.generate (G i)) :=
    Few.checked (fun i => Final.checked (pg i)) (c:=2^27+2^18)
      (fun i => by rw [eq])
  apply Prepared.cond ((Known.nat s 28).nle g.verts.fcard.digits.digits)
  · intro J t f r e
    have E (j : J) : Final.generate (G (f j)) = Final.large (G (f j)) (logLength (α (f j)))
        (Schedule.depth (length (α (f j))) (logLength (α (f j)))) (initial (length (α (f j)))) :=
      ite_eq_left (e j)
    have g' := g.pull r
    have c := chart g'.verts (fun j => (r.scale j).trans (eq _)) e
    apply Prepared.congr _ (fun j => (E j).symm)
    apply Prepared.build ((few.pull r).congr E) (fun _ => g'.paperBuild c (fun _ => pg _))
    intro K w u d y k _ B
    exact (g'.pull d).finishBoth (c.pull d) k.snd.fst k.snd.snd B
  · intro J t f r e
    have E (j : J) : Final.generate (G (f j)) = Sharp.Halve.generate (G (f j)) :=
      ite_eq_right (e j)
    exact ((g.pull r).halve ((few.pull r).congr E)).congr (fun j => (E j).symm)

theorem paperProgram :
    ∃ (p : Prog) (c : ℕ), ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), Perfect G →
      Run p (graphInput G) (output (Final.formulation G)) (2^(c*rowscale n)) := by
  let _ : ∀ i : Instance, Nonempty (Fin i.n) := fun i => ⟨⟨0,i.pos⟩⟩
  have g := access
  have q := (g.paperGenerate Instance.perfect (fun i => by rw [Fintype.card_fin]; rfl)).compile g.verts
  obtain ⟨p,c,hc⟩ := (g.verts.packet q).seen
  exact ⟨p,c,fun n _ G pg => hc ⟨n,G,NeZero.pos n,pg⟩⟩

theorem paperBinary :
    Binary.Can Binary.input (fun i => Binary.printRows (Final.formulation i.G)) := by
  obtain ⟨p,c,h⟩ := paperProgram
  have compute (i : Binary.Instance) :=
    (h i.n i.G i.pg).execute _ (Tape.read_adjacency i.G i.adj i.spec)
  have size : Small Binary.input.base (fun i => (p.execute (Tape.adjacency i.n i.adj)).2) :=
    ⟨c,fun i => (compute i).2⟩
  exact (Binary.known_graph.simulate p size).toNumbers.congr (fun i => Binary.emit (compute i).1)

end Lemmata.PerfectComm.StabGen.Time
