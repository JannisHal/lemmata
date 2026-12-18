module

public import Lemmata.PerfectComm.Deterministic.Sharp.Dispatch
public import Lemmata.PerfectComm.Deterministic.Time.IO

@[expose] public section

/-! A uniform program for the generator with the explicit size coefficient.
The time proof uses the numerical tree bound on every refinement. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

open Lemmata.PerfectComm Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable [∀ i, Fintype (α i)] {G : ∀ i, SimpleGraph (α i)}
  {U V X Y Z D : ∀ i, Finset (α i)} {L : ∀ i, Finset (Finset (α i))}
  {v₁ v₂ v₃ : ∀ i, α i} {μ ν : ∀ i, α i → ℝ} {r z : I → ℝ} {e : I → Bool}

open StabGen.Sharp
variable {F : ∀ i, SimpleGraph (α i)}
variable {H d : I → ℕ}

variable [∀ i, Nonempty (α i)]

theorem Access.preciseWalk (g : Access s G) (c : Ready s α H d) (v : Known s V)
    (few : Few s (fun i => Level.make (G i) (H i) (d i) (V i) Finish.white)) :
    Prepared s (fun i => Precise.walk (G i) (H i) (script (d i)) (V i) (init (α i))) := by
  let S := fun i j => Precise.walk (G i) (H i) ((script (d i)).take j) (V i) (init (α i))
  have small : Few s (fun i => S i (script (d i)).length) := by
    apply few.mono
    intro i
    unfold S
    rw [List.take_length,Precise.walk_script]
    exact (Tree.nodes_map (Level.make (G i) (H i) (d i) (V i) Finish.white)
      (fun _ x => (Finish.white,x,([] : List (Saved (α i)))))).le
  obtain ⟨b,hb⟩ := g.verts.short
  have K := c.clock.script
  have clock := K.short.length
  have width := c.clock.stateWidth g.verts (Small.budget s b) clock
  apply Prepared.congr (T:=fun i => S i (script (d i)).length) _ (fun i => by simp [S])
  apply Prepared.iterate g.verts S K.length clock small (fun _ => Precise.walk_mono ..) width
  · intro i j hj e he
    exact (Precise.prefix_safe hj.le he).width (hb i) hj.le
  · exact Prepared.done v g.verts.init
  · intro J t f r j n lt prev total
    let cmd := fun u => (script (d (f u)))[j u]'(lt u)
    have eq (u : J) : S (f u) (j u+1) = (S (f u) (j u)).bind
        (Precise.dispatch (G (f u)) (H (f u)) (cmd u)) := Precise.walk_succ (lt u) _ _
    have inst : Known t cmd := (K.pull r).get n lt
    have le (u : J) : (cmd u).2 ≤ d (f u) := (command_le (List.getElem_mem (lt u))).2
    apply Prepared.congr _ (fun u => (eq u).symm)
    apply Prepared.build (total.congr eq) (fun _ => prev)
    intro K w u b x k _ B
    exact (g.pull (b.trans r)).preciseDispatch (c.pull (b.trans r)) (inst.pull b) (fun _ => le _)
      k.snd.fst k.snd.snd B

theorem Access.preciseMake (g : Access s G) (c : Ready s α H d) (v : Known s V)
    (few : Few s (fun i => Level.make (G i) (H i) (d i) (V i) Finish.white)) :
    Prepared s (fun i => Level.make (G i) (H i) (d i) (V i) Finish.white) := by
  let T := fun i => Precise.walk (G i) (H i) (script (d i)) (V i) (init (α i))
  have eq (i : I) : (T i).bind (fun U z => Tree.done U z.2.1) =
      Level.make (G i) (H i) (d i) (V i) Finish.white := by
    unfold T
    rw [Precise.walk_script,Tree.bind_assoc]
    exact Tree.bind_done _
  apply Prepared.congr _ eq
  apply (g.preciseWalk c v few).bind
  intro J t f r y k _
  exact Prepared.done k.snd.fst k.snd.snd.snd.fst

theorem Access.preciseGenerate (g : Access s G) (pg : ∀ i, Perfect (G i))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i))) :
    Prepared s (fun i => Sharp.generate (G i)) := by
  have few : Few s (fun i => Sharp.generate (G i)) := by
    have N := (Small.const s 241000).mul (Small.scale s)
    apply ((N.add (Small.const s 1)).mul (Small.budget s 241000)).mono
    intro i
    rw [budget,eq]
    exact (Sharp.checked (pg i)).size.2.2.2
  unfold Sharp.generate at few ⊢
  apply Prepared.cond ((Known.nat s 28).nle g.verts.fcard.digits.digits)
  · intro J t f r e
    have E (j : J) : Sharp.generate (G (f j)) = Level.generate (G (f j)) :=
      ite_eq_left (e j)
    have g' := g.pull r
    have c := ready g'.verts (fun j => (r.scale j).trans (eq _)) e
    apply Prepared.congr _ (fun j => (E j).symm)
    apply Prepared.build ((few.pull r).congr E) (g'.preciseMake c g'.verts)
    intro K w u d y k _ _
    have B := c.clock.bound.mono
      (b:=fun j => 2 * Level.width (digits (digits (Fintype.card (α (f j))))))
      (fun _ => by omega)
    exact (g'.pull d).finish (c.clock.km.pull d) (c.clock.tm.pull d) (B.pull d)
      k.snd.fst k.snd.snd
  · intro J t f r e
    have E (j : J) : Sharp.generate (G (f j)) = Halve.generate (G (f j)) :=
      ite_eq_right (e j)
    exact ((g.pull r).halve ((few.pull r).congr E)).congr (fun j => (E j).symm)

theorem Access.preciseFormulation (g : Access s G) (pg : ∀ i, Perfect (G i))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i))) :
    Known s (fun i => Sharp.formulation (G i)) :=
  (g.preciseGenerate pg eq).compile g.verts

theorem preciseProgram :
    ∃ (p : Prog) (c : ℕ), ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), Perfect G →
      Run p (graphInput G) (output (Sharp.formulation G)) (2^(c*rowscale n)) := by
  let _ : ∀ i : Instance, Nonempty (Fin i.n) := fun i => ⟨⟨0,i.pos⟩⟩
  have g := access
  have q := g.preciseFormulation Instance.perfect (fun i => by rw [Fintype.card_fin]; rfl)
  obtain ⟨p,c,hc⟩ := (g.verts.packet q).seen
  exact ⟨p,c,fun n _ G pg => hc ⟨n,G,NeZero.pos n,pg⟩⟩

end Lemmata.PerfectComm.StabGen.Time
