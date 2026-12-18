module

public import Lemmata.PerfectComm.Paper.Time.Dispatch
public import Lemmata.PerfectComm.Paper.Time.Simulate

@[expose] public section

/-! Generate the complete stage tree, including every formal branch of every call. -/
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

theorem Known.initCall (k : Known s (fun i => (univ : Finset (α i)))) :
    Known s (fun i => Call.init (α i)) :=
  ((k.constant (Known.one _)).pair (Known.empty s α)).pair
    ((Known.noReport s α).pair (Known.nil _ _))

variable [∀ i, Nonempty (α i)]

theorem Access.callWalk (g : Access s G) (h : Chart s α d u)
    (few : Few s (fun i =>
      Det.build (G i) (logLength (α i)) (u i) (d i) univ Finish.white)) :
    Prepared s (fun i => Call.walk (G i) (logLength (α i)) (u i) (script (d i))
      univ (Call.init (α i))) := by
  let S := fun i j => Call.walk (G i) (logLength (α i)) (u i) ((script (d i)).take j)
    univ (Call.init (α i))
  have small : Few s (fun i => S i (script (d i)).length) := by
    apply few.mono
    intro i
    unfold S
    rw [List.take_length,Call.full]
    exact (Tree.nodes_map (Det.build (G i) (logLength (α i)) (u i) (d i) univ Finish.white)
      (fun _ x => ((Finish.white,(∅ : Finset (α i))),x,([] : List (Call.Frame (α i)))))).le
  obtain ⟨b,hb⟩ := g.verts.short
  have K := h.kd.script h.td (h.power (j:=d) (fun _ => le_rfl))
  have clock := K.short.length
  have width := h.storage g.verts (Small.budget s b) clock
  apply Prepared.congr (T:=fun i => S i (script (d i)).length) _ (fun i => by simp [S])
  apply Prepared.iterate g.verts S K.length clock small (fun _ => Call.walk_mono ..) width
  · intro i j hj e he
    exact (Call.prefix_safe hj.le he).width (hb i) hj.le
  · exact Prepared.done g.verts g.verts.initCall
  · intro J t f r j n lt prev total
    let cmd := fun u => (script (d (f u)))[j u]'(lt u)
    have eq (a : J) : S (f a) (j a+1) = (S (f a) (j a)).bind
        (Call.dispatch (G (f a)) (logLength (α (f a))) (u (f a)) (cmd a)) := Call.walk_succ (lt a) _ _
    have inst : Known t cmd := (K.pull r).get n lt
    have le (a : J) : cmd a ∈ script (d (f a)) := List.getElem_mem (lt a)
    apply Prepared.congr _ (fun a => (eq a).symm)
    apply Prepared.build (total.congr eq) (fun _ => prev)
    intro K w u b x k _ B
    exact (g.pull (b.trans r)).callDispatch (h.pull (b.trans r)) (inst.pull b) (fun _ => le _)
      k.snd.fst k.snd.snd B

theorem Access.paperBuild (g : Access s G) (h : Chart s α d u) (pg : ∀ i, Perfect (G i)) :
    Prepared s (fun i => Det.build (G i) (logLength (α i)) (u i) (d i) univ Finish.white) := by
  have few := Few.checked (fun i => Det.build_ok (pg i) (h.profile i) (Schedule.digits_bound _)
    (Schedule.digits_bound _) le_rfl univ Finish.white Finish.white_nn)
    (fun i => h.cost i _ le_rfl)
  let T := fun i => Call.walk (G i) (logLength (α i)) (u i) (script (d i))
    univ (Call.init (α i))
  have eq (i : I) : (T i).bind (fun U z => Tree.done U z.2.1) =
      Det.build (G i) (logLength (α i)) (u i) (d i) univ Finish.white := by
    unfold T
    rw [Call.full,Tree.bind_assoc]
    exact Tree.bind_done _
  apply Prepared.congr _ eq
  apply (g.callWalk h few).bind
  intro J t f r y k _
  exact Prepared.done k.snd.fst k.snd.snd.snd.fst

end Lemmata.PerfectComm.StabGen.Time
