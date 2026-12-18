module

public import Lemmata.PerfectComm.Paper.Time.Refiner

@[expose] public section

/-! The weight floor, restriction of lists, mixed vertices and public representatives. -/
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

omit [∀ i, Fintype (α i)] in
theorem Known.clipped (k : Known s V) (z : Known s l) :
    Known s (fun i => clip (V i) (l i)) := by
  apply z.map
  intro J t u d x n _
  exact n.fst.pair (n.snd.inter (k.pull d))

theorem Known.floored (h : Known s μ) (z : Known s l)
    (n : Known s a) (ta : Small s a) (k : Known s b) (tb : Small s b) :
    Known s (fun i => Paper.weight (μ i) (a i) (b i) (l i)) := by
  have E := h.damp z n ta
  have B := k.pow2 tb
  apply h.domain.tabulate
  intro J t u d x m
  exact ((E.pull d).lookup m).max (((h.pull d).lookup m).div (B.pull d))

omit [∀ i, Fintype (α i)] in
theorem Known.pairs (z : Known s l) : Known s (fun i => Merge.pairs (l i)) :=
  (z.lane (Known.bool s true)).product (z.lane (Known.bool s false))

omit [∀ i, Fintype (α i)] in
theorem Known.mixed (v : Known s V) (z : Known s l) :
    Known s (fun i => Merge.mixed (V i) (l i)) := by
  apply z.pairs.biUnion
  intro J t u d x n _
  exact (v.pull d).inter (n.fst.inter n.snd)

omit [∀ i, Fintype (α i)] in
theorem Known.pointsHeld (v : Known s V) (z : Known s l) :
    Known s (fun i => Merge.points (V i) (l i)) := by
  apply z.pairs.biUnion
  intro J t u d x n _
  have P := (v.pull d).inter (n.fst.inter n.snd)
  exact Known.dite P.nonempty (fun r h => ((P.pull r).least h).singleton)
    (fun _ _ => Known.empty _ _)

end Lemmata.PerfectComm.StabGen.Time
