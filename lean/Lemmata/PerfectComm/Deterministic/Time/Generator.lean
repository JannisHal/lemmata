module

public import Lemmata.PerfectComm.Deterministic.Time.Dispatch
public import Lemmata.PerfectComm.Deterministic.Time.Compile
public import Lemmata.PerfectComm.Deterministic.Certified

@[expose] public section

/-! Running the complete generator. Each prefix and each local call
is charged by the program calculus. The combinatorial size theorem
is used to bound the number of records in intermediate tables. -/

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

variable [∀ i, Nonempty (α i)] {m d : I → ℕ}

theorem Access.walk (g : Access s G) (h : ℕ) (c : Clock s α m d) (v : Known s V)
    (few : Few s (fun i => Build.make (G i) h (m i) (d i) (V i) Finish.white)) :
    Prepared s (fun i => Time.walk (G i) h (m i) (script (d i)) (V i) (init (α i))) := by
  let S := fun i j => Time.walk (G i) h (m i) ((script (d i)).take j) (V i) (init (α i))
  have small : Few s (fun i => S i (script (d i)).length) := by
    apply few.mono
    intro i
    unfold S
    rw [List.take_length,walk_script]
    exact (Tree.nodes_map (Build.make (G i) h (m i) (d i) (V i) Finish.white)
      (fun _ x => (Finish.white,x,([] : List (Saved (α i)))))).le
  obtain ⟨b,hb⟩ := g.verts.short
  have K := c.script
  have clock := K.short.length
  have width := c.stateWidth g.verts (Small.budget s b) clock
  apply Prepared.congr (T:=fun i => S i (script (d i)).length) _ (fun i => by simp [S])
  apply Prepared.iterate g.verts S K.length clock small (fun _ => walk_mono ..) width
  · intro i j hj e he
    exact (prefix_safe hj.le he).width (hb i) hj.le
  · exact Prepared.done v g.verts.init
  · intro J t f r j n lt prev total
    let cmd := fun u => (script (d (f u)))[j u]'(lt u)
    have eq (u : J) : S (f u) (j u+1) = (S (f u) (j u)).bind
        (Time.dispatch (G (f u)) h (m (f u)) (cmd u)) := walk_succ (lt u) _ _
    have inst : Known t cmd := (K.pull r).get n lt
    have le (u : J) : (cmd u).2 ≤ d (f u) := (command_le (List.getElem_mem (lt u))).2
    apply Prepared.congr _ (fun u => (eq u).symm)
    apply Prepared.build (total.congr eq) (fun _ => prev)
    intro K w u b x k _ B
    exact (g.pull (b.trans r)).dispatch h (c.pull (b.trans r)) (inst.pull b) (fun _ => le _)
      k.snd.fst k.snd.snd B

theorem Access.make (g : Access s G) (h : ℕ) (c : Clock s α m d) (v : Known s V)
    (few : Few s (fun i => Build.make (G i) h (m i) (d i) (V i) Finish.white)) :
    Prepared s (fun i => Build.make (G i) h (m i) (d i) (V i) Finish.white) := by
  let T := fun i => Time.walk (G i) h (m i) (script (d i)) (V i) (init (α i))
  have eq (i : I) : (T i).bind (fun U z => Tree.done U z.2.1) =
      Build.make (G i) h (m i) (d i) (V i) Finish.white := by
    unfold T
    rw [walk_script,Tree.bind_assoc]
    exact Tree.bind_done _
  apply Prepared.congr _ eq
  apply (g.walk h c v few).bind
  intro J t f r y k _
  exact Prepared.done k.snd.fst k.snd.snd.snd.fst

theorem Access.generate (g : Access s G) {h H : ℕ} (deep : Base.Deep h)
    (wide : Base.Wide h H) (pg : ∀ i, Perfect (G i))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i))) :
    Prepared s (fun i => StabGen.generate h H (G i)) := by
  have clock := clock_of_scale g.verts eq H (by have := wide.1; omega)
  have few : Few s (fun i => StabGen.generate h H (G i)) := by
    have N := (Small.const s (bitConst H)).mul (Small.scale s)
    apply ((N.add (Small.const s 1)).mul (Small.budget s (bitConst H))).mono
    intro i
    rw [budget,eq]
    exact (generate_checked deep wide (pg i)).size.2.2.2
  unfold StabGen.generate at *
  apply Prepared.build few (g.make h clock g.verts)
  intro J t f d y k _ _
  have B := clock.bound.mono (b:=fun i => 2*(H*(depth (digits (Fintype.card (α i)))+1)))
    (fun _ => by omega)
  exact (g.pull d).finish (clock.km.pull d) (clock.tm.pull d) (B.pull d) k.snd.fst k.snd.snd

theorem Access.formulation (g : Access s G) {h H : ℕ} (deep : Base.Deep h)
    (wide : Base.Wide h H) (pg : ∀ i, Perfect (G i))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i))) :
    Known s (fun i => StabGen.formulation h H (G i)) :=
  (g.generate deep wide pg eq).compile g.verts

end Lemmata.PerfectComm.StabGen.Time
