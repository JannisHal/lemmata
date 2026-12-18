module

public import Lemmata.PerfectComm.Deterministic.Time.Generator

@[expose] public section

/-! Concrete input and output formats. The input labels are 0,...,n−1.
The output contains the variable table, the affine normalization, the
coordinate map back to the vertices, and every sparse row. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm

def graphInput {n : ℕ} (G : SimpleGraph (Fin n)) := enc (n,edges G)

def packet {A : Type} [Fintype A] (Q : LP.System A) :=
  (LP.columns Q,(LP.root (α:=A) none,(1:ℕ)),(fun v : A => LP.root (some v)),Q)

def output {n : ℕ} (Q : LP.System (Fin n)) := enc (packet Q)

theorem output_injective {n : ℕ} : Function.Injective (output (n:=n)) := by
  intro Q R h
  exact congrArg (fun z => z.2.2.2) (show packet Q = packet R from Codec.inj h)

theorem input_injective {n : ℕ} : Function.Injective (graphInput (n:=n)) := by
  intro G H h
  have eq : edges G = edges H :=
    congrArg Prod.snd (show (n,edges G) = (n,edges H) from Codec.inj h)
  ext x y
  have e : (x,y) ∈ edges G ↔ (x,y) ∈ edges H := by rw [eq]
  simpa [edges] using e

structure Instance where
  n : ℕ
  graph : SimpleGraph (Fin n)
  pos : 0 < n
  perfect : Perfect graph

def blank : World Instance where
  scale i := rowscale i.n
  positive i := (digits_pos i.n).trans_le (length_le _)
  input _ := []
  bounded := ⟨0,fun _ => Fits.nil _⟩

theorem input_packed : Packed blank (fun i => graphInput i.graph) := by
  have n : Small blank Instance.n :=
    ⟨1,fun i => (below i.n).le.trans (Nat.pow_le_pow_right (by decide)
      (by rw [one_mul]; exact length_le _))⟩
  apply Packed.pair (Short.nat n)
  apply Short.of_small (u:=fun i => edges i.graph)
    ((n.mul n).mul (((n.add n).add (Small.const _ 1)).add (Small.const _ 1)))
  intro i
  have len : (edges i.graph).card ≤ i.n*i.n := by simpa using card_le_univ (edges i.graph)
  apply Fits.mono _ (Nat.mul_le_mul_right _ len)
  apply Size.set
  intro t _
  exact Size.pair (Size.nat t.1.isLt) (Size.nat t.2.isLt)

def inputs : World Instance where
  scale i := rowscale i.n
  positive := blank.positive
  input i := graphInput i.graph
  bounded := input_packed

theorem access : Access inputs Instance.graph := by
  have h : Known inputs (fun i => (i.n,edges i.graph)) := Seen.input inputs
  have small : Small inputs Instance.n :=
    ⟨1,fun i => (below i.n).le.trans (Nat.pow_le_pow_right (by decide)
      (by rw [one_mul]; exact length_le _))⟩
  exact ⟨h.fst.univFin small,h.snd⟩

variable {I : Type} {s : World I} {α : I → Type} [∀ i, Fintype (α i)] [∀ i, Codec (α i)]
    {Q : ∀ i, LP.System (α i)}

theorem Known.columns (v : Known s (fun i => (univ : Finset (α i)))) (h : Known s Q) :
    Known s (fun i => LP.columns (Q i)) := by
  unfold LP.columns
  apply Known.union
  · apply v.univOption.image
    intro J t f d x k _
    exact k.root
  · apply h.biUnion
    intro J t f d x k _
    exact k.snd.fst.union k.snd.snd

theorem Known.packet (v : Known s (fun i => (univ : Finset (α i)))) (h : Known s Q) :
    Known s (fun i => Time.packet (Q i)) := by
  apply (v.columns h).pair
  apply ((Known.none s α).root.pair (Known.nat s 1)).pair
  apply Known.pair _ h
  apply v.tabulate
  intro J t f d x k
  exact k.some.root

theorem program {h H : ℕ} (deep : Base.Deep h) (wide : Base.Wide h H) :
    ∃ (p : Prog) (c : ℕ), ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), Perfect G →
      Run p (graphInput G) (output (formulation h H G)) (2^(c*rowscale n)) := by
  let _ : ∀ i : Instance, Nonempty (Fin i.n) := fun i => ⟨⟨0,i.pos⟩⟩
  have g := access
  have q := g.formulation deep wide Instance.perfect (fun i => by rw [Fintype.card_fin]; rfl)
  obtain ⟨p,c,hc⟩ := (g.verts.packet q).seen
  exact ⟨p,c,fun n _ G pg => hc ⟨n,G,NeZero.pos n,pg⟩⟩

end Lemmata.PerfectComm.StabGen.Time
