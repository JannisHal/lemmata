module

public import Lemmata.PerfectComm.Deterministic.Sharp.Exact
public import Lemmata.PerfectComm.Deterministic.Sharp.SeedTime
public import Lemmata.PerfectComm.Deterministic.Time.Limits

@[expose] public section

/-! Generating the halving tree from the adjacency table. -/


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

namespace Access

theorem halvingMove (g : Access s G) (f : Known s e) (k : Known s V) (l : Known s D) :
    Prepared s (fun i => Halve.move (G i) (e i) (V i) (D i)) := by
  have H := g.color f
  have b : Known s (fun i => !(e i)) :=
    (f.isTrue.not.toBool).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp
  have first : Prepared s (fun i => Tree.send (V i) (e i) (choices (D i) 1)
      (Halve.drop (Weighted.color (G i) (e i)) (V i) (D i))) := by
    apply Prepared.send k f (l.choicesConst 1)
    intro J t u d x n _
    exact Known.ite (n.eq (Known.empty _ _)) (l.pull d)
      ((k.pull d).diff (n.union ((H.pull d).shadow (k.pull d) n)))
  unfold Halve.move
  apply first.bind
  intro J t u d x n _
  have P := (H.pull d).shadow (k.pull d) n.snd.snd
  apply Prepared.bind (Prepared.send n.snd.fst (b.pull d) (Known.flags _) _)
  · intro K w v r y m _
    exact Prepared.done m.snd.fst (Known.unitVal _)
  · intro K w v r y m _
    exact Known.ite m.isTrue (n.snd.snd.pull r) (P.pull r)

theorem halvingRound (g : Access s G) (k : Known s V) :
    Prepared s (fun i => Halve.round (G i) (V i) ()) := by
  have low : Known s (fun i => Halve.low (G i) (V i)) := by
    apply k.filter
    intro J t u d x n _
    exact ((Known.nat t 2).nmul ((g.pull d).nbr (k.pull d) n).card).nle (k.card.pull d)
  apply (g.halvingMove (Known.bool _ true) k low).bind
  intro J t u d x n _
  exact (g.pull d).halvingMove (Known.bool _ false) n.snd.fst n.snd.fst

theorem halve (g : Access s G) (few : Few s (fun i => Halve.generate (G i))) :
    Prepared s (fun i => Halve.generate (G i)) := by
  have K : Known s (fun i => digits (Fintype.card (α i))) := by
    simpa only [card_univ,digits] using g.verts.card.digits
  have T : Small s (fun i => digits (Fintype.card (α i))) :=
    (g.verts.short.card.add (Small.const _ 1)).mono
      (fun i => by rw [card_univ]; exact Nat.succ_le_succ (Nat.log_le_self _ _))
  apply Prepared.iterate g.verts (fun i j => Halve.walk (G i) j univ) K T few _
    (Small.const s 0) (fun _ _ _ _ _ => Fits.nil _)
    (Prepared.done g.verts (Known.unitVal _))
  · intro J t f r j _ _ prev _
    simp only [Halve.succ]
    apply prev.bind
    intro K w u d x n _
    exact (g.pull (d.trans r)).halvingRound n.snd.fst
  · intro i
    apply monotone_nat_of_le_succ
    intro j
    rw [Halve.succ]
    exact Tree.nodes_le_bind ..

end Access
end Lemmata.PerfectComm.StabGen.Time
