module

public import Lemmata.PerfectComm.Paper.Cut
public import Lemmata.PerfectComm.Deterministic.Sharp.Compute
public import Lemmata.PerfectComm.Deterministic.Time.BinaryInput

@[expose] public section

/-! A polynomial-time algorithm for Lemma 4.2. The input is a rational tape
encoding the edge table and the vertex weights. The program and exponent
are fixed before quantifying over all inputs. -/
namespace Lemmata.PerfectComm.Paper.Cut
open Finset StabGen StabGen.Sharp StabGen.Time Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm (digits)

/-- The adjacency table followed by the table of rational weights. -/
def input {n : ℕ} (adj : Fin n → Fin n → Bool) (w : Fin n → ℚ) : Tape :=
  Tape.pair (Tape.adjacency n adj) (Tape.frame (Tape.sort
    (List.ofFn fun i : Fin n => Tape.pair (Tape.nat i.val) [w i])))

noncomputable section
open Classical

theorem read_input {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (h : ∀ i j, adj i j = true ↔ G.Adj i j) (w : Fin n → ℚ) :
    (input adj w).read = enc ((n,edges G),fun x => (w x : ℝ)) := by
  rw [input,Tape.read_pair,Tape.read_adjacency G adj h,Tape.read_frame,Tape.read_sort]
  congr 1
  change _ = Word.table ((tab fun x => (w x : ℝ)).image enc)
  unfold Word.table tab
  congr 2
  ext u
  simp only [List.mem_toFinset,List.mem_map,List.mem_ofFn,mem_image,mem_univ,
    true_and]
  simp [Tape.read_pair,Tape.read_nat,show ∀ q : ℚ, Tape.read [q] = [(q:ℝ)] from fun _ => rfl]
  rfl

variable {I : Type} {s : World I} {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
  {G : ∀ i, SimpleGraph (α i)} {V : ∀ i, Finset (α i)} {μ : ∀ i, α i → ℝ}

theorem known_units (h : Known s μ) (k : Known s V) :
    Known s (fun i => units (μ i) (V i)) := by
  have B : Known s (fun _ => (2097152:ℝ)) := by simpa using Known.real _ 2097152
  apply h.domain.tabulate
  intro J t u d x n
  exact Known.ite (n.mem (k.pull d))
    ((((h.pull d).lookup n).mul (B.pull d)).div ((h.mass k).pull d)) (Known.zero _)

theorem known_light (g : Access s G) (h : Known s μ) (k : Known s V) :
    Truth s (fun i => lightSet (G i) (μ i) (V i)) := by
  have a : Known s (fun _ => (8192:ℝ)) := by simpa using Known.real _ 8192
  have b : Known s (fun _ => (16:ℝ)) := by simpa using Known.real _ 16
  have hm := h.mass k
  refine (a.le hm).and ((g.sparse h k (hm.div b)).and
    ((k.card.nle (Known.nat _ 1)).or ?_))
  apply k.all
  intro J t u d x m _
  exact ((h.pull d).lookup m).lt (Known.one _)

theorem known_good {C : ∀ i, Choice (α i)} (g : Access s G) (h : Known s μ)
    (c : Known s C) : Truth s (fun i => good (G i) (μ i) (C i)) := by
  have f := g.color c.snd.fst
  have cut := f.hole h c.snd.snd.fst c.snd.snd.snd
  have set := known_light f h c.snd.snd.fst
  apply Truth.cond c.fst.isTrue
  · intro J t u d z
    exact (cut.pull d).congr (fun i => by simp [good,z i])
  · intro J t u d z
    exact (set.pull d).congr (fun i => by simp [good,z i])

theorem known_find (g : Access s G) (h : Known s μ) (k : Known s V) :
    Known s (fun i => find (G i) (μ i) (V i)) := by
  have u := known_units h k
  have L := g.sharpPool u k 32
  have F := Known.flags s
  have empty := Known.empty s α
  have b := Known.bool s false
  exact ((F.product (F.product (L.product L))).filter
    (fun i => good (G i) (units (μ i) (V i))) (fun {_ _ _} d {_} m _ =>
       known_good (g.pull d) (u.pull d) m)).orDefault (b.pair (b.pair (empty.pair empty)))

private structure Data where
  n : ℕ
  graph : SimpleGraph (Fin n)
  adj : Fin n → Fin n → Bool
  ok : ∀ i j, adj i j = true ↔ graph.Adj i j
  w : Fin n → ℚ

private def Data.tape (i : Data) := input i.adj i.w

private def world : World Data where
  scale i := digits i.tape.width
  positive i := digits_pos _
  input i := i.tape.read
  bounded := ⟨1,fun i => Tape.width_le.mp (by rw [one_mul]; exact (below _).le)⟩

private theorem search :
    Known world (fun i => find i.graph (fun x => (i.w x : ℝ)) univ) := by
  have raw : Known world (fun i => ((i.n,edges i.graph),fun x => (i.w x : ℝ))) :=
    (Seen.input world).congr fun i => read_input _ _ i.ok _
  have g : Access world Data.graph := ⟨raw.snd.domain,raw.fst.snd⟩
  exact known_find g raw.snd g.verts

set_option maxHeartbeats 600000 in
/-- Uniform charged bit work, polynomial in the maximum of the number of
input cells and their binary widths. -/
theorem polynomial_cut :
    ∃ (p : Prog) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
      (w : Fin n → ℚ), (∀ i j, adj i j = true ↔ G.Adj i j) → No5 G →
      let μ := fun i => (w i : ℝ)
      NN μ → 0 < Weighted.mass μ univ →
      let u := input adj w
      ∃ choice : Choice (Fin n), Result G μ univ choice ∧
        (p.execute u).1.read = enc choice ∧ (p.execute u).2 ≤ (2*(u.width+1))^C := by
  obtain ⟨p,C,h⟩ := search.seen
  refine ⟨p,C,?_⟩
  intro n G adj w hG free μ nn pos u
  let i : Data := ⟨n,G,adj,hG,w⟩
  have hi : Run p u.read (enc (find G μ univ)) (2^(C * digits u.width)) := h i
  obtain ⟨out,cost⟩ := hi.execute u rfl
  refine ⟨find G μ univ,weighted_cut free nn pos,out,cost.trans ?_⟩
  rw [mul_comm, pow_mul]
  apply Nat.pow_le_pow_left
  rw [digits,pow_succ']
  apply Nat.mul_le_mul_left
  by_cases z : u.width = 0
  · simp [z]
  exact (Nat.pow_log_le_self _ z).trans (Nat.le_succ _)

end
end Lemmata.PerfectComm.Paper.Cut
