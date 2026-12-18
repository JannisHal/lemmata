module

public import Lemmata.PerfectComm.Deterministic.Time.Graph
public import Lemmata.PerfectComm.Deterministic.Coloring
public import Lemmata.PerfectComm.Deterministic.Time.Search

@[expose] public section

/-! Running the integer projection search by bounded iteration. No
feasibility decision is assumed in the program model. -/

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
variable {C R : ∀ i, Finset (Finset (α i))} {δ : ∀ i, α i → ℕ}
    {A : Type} [Fintype A] [Codec A]

theorem grid_succ (C R : Finset (Finset A)) (q k : ℕ) (d : A → ℕ) :
    Grid.iterate C R q (k+1) d = Grid.step C R q (Grid.iterate C R q k d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => exact ih _

namespace Known

theorem onSet (h : Known s δ) (k : Known s V) :
    Known s (fun i => ∑ x ∈ V i, δ i x) :=
  k.nsum δ (fun {_ _ _} d {_} m _ => (h.pull d).lookup m)

theorem raiseOn (h : Known s δ) (k : Known s V) :
    Known s (fun i => Grid.raiseOn (V i) (δ i)) := by
  apply h.domain.tabulate
  intro J t f d x m
  have y := (h.pull d).lookup m
  exact Known.ite (m.mem (k.pull d)) (y.nadd (Known.nat _ 1)) y

theorem lowerOn (h : Known s δ) (k : Known s V) :
    Known s (fun i => Grid.lowerOn (V i) (δ i)) := by
  apply h.domain.tabulate
  intro J t f d x m
  have y := (h.pull d).lookup m
  exact Known.ite (m.mem (k.pull d)) (y.nsub (Known.nat _ 1)) y

theorem gridStep (c : Known s C) (l : Known s R) (q : Known s a) (h : Known s δ) :
    Known s (fun i => Grid.step (C i) (R i) (a i) (δ i)) := by
  have n := h.domain.fcard
  have H := c.filter (fun i K => a i + Fintype.card (α i) < ∑ x ∈ K, δ i x)
    (fun {_ _ _} d {_} m _ => ((q.nadd n).pull d).nlt ((h.pull d).onSet m))
  have L := l.filter (fun i K => (∑ x ∈ K, δ i x) + Fintype.card (α i) < a i)
    (fun {_ _ _} d {_} m _ => (((h.pull d).onSet m).nadd (n.pull d)).nlt (q.pull d))
  unfold Grid.step
  dsimp only
  apply Known.dite H.nonempty
  · intro J t f d e
    exact (h.pull d).lowerOn ((H.pull d).least e)
  · intro J t f d _
    apply Known.dite (L.pull d).nonempty
    · intro K w u b e
      exact (h.pull (b.trans d)).raiseOn ((L.pull (b.trans d)).least e)
    · intro K w u b _
      exact h.pull (b.trans d)

theorem grid (v : Known s (fun i => (univ : Finset (α i))))
    (c : Known s C) (l : Known s R) (q : Known s a) (size : Small s a) :
    Known s (fun i => Grid.solve (C i) (R i) (a i)) := by
  have count := (v.fcard.nmul (q.npow 2)).nadd (Known.nat s 1)
  have time := (v.bound.mul (size.pow 2)).add (Small.const _ 1)
  apply Known.iterate (fun i j => Grid.iterate (C i) (R i) (a i) j (fun _ => 0))
    count time (v.constant (Known.nat _ 0))
  · obtain ⟨b,hb⟩ := v.short
    have one := Small.const s 1
    obtain ⟨d,hd⟩ := v.bound.mul ((((Small.budget s b).add time).add one).add one)
    refine ⟨d,fun i j hj => ?_⟩
    apply Fits.mono _ (hd i)
    apply Size.funBound (A:=α i) (hb i)
    intro x
    have le := Grid.iterate_bound (C i) (R i) (a i) j 0 (fun _ => 0) (fun _ => le_rfl) x
    exact Size.nat (le.trans_lt (by simpa using hj))
  · intro J t f d j _ _ prev
    exact ((c.pull d).gridStep (l.pull d) (q.pull d) prev).congr (fun _ => (grid_succ ..).symm)

theorem gridFits (c : Known s C) (l : Known s R) (q : Known s a) (h : Known s δ) :
    Truth s (fun i => Grid.Fits (C i) (R i) (a i) (Fintype.card (α i)) (δ i)) := by
  have n := h.domain.fcard
  unfold Grid.Fits
  apply Truth.and
  · apply c.all
    intro J t f d y m _
    exact ((h.pull d).onSet m).nle ((q.nadd n).pull d)
  · apply l.all
    intro J t f d y m _
    exact (q.pull d).nle (((h.pull d).onSet m).nadd (n.pull d))

end Known

def ChoiceBound (s : World I) (α : I → Type) [∀ i, Fintype (α i)] (a : I → ℕ) :=
  Small s (fun i => (Fintype.card (α i)+1)^a i)

omit [∀ i, Codec (α i)] in
theorem ChoiceBound.pull (h : ChoiceBound s α a) (r : Refines t s f) :
    ChoiceBound t (fun j => α (f j)) (fun j => a (f j)) := Small.pull h r

omit [∀ i, Codec (α i)] in
theorem ChoiceBound.mono (h : ChoiceBound s α a) (le : ∀ i, b i ≤ a i) :
    ChoiceBound s α b :=
  Small.mono h (fun i => Nat.pow_le_pow_right (Nat.succ_pos _) (le i))

omit [∀ i, Codec (α i)] in
theorem ChoiceBound.set (h : ChoiceBound s α a) (V : ∀ i, Finset (α i)) :
    Small s (fun i => ((V i).card+1)^a i) :=
  Small.mono h (fun _ => Nat.pow_le_pow_left (Nat.add_le_add_right (card_le_univ _) _) _)

theorem Known.subsets (k : Known s V) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α a) : Known s (fun i => StabGen.choices (V i) (a i)) :=
  k.choices n time (bound.set _)

theorem Access.rows (g : Access s G) (k : Known s V) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α a) :
    Known s (fun i => Hit.rows (G i) (V i) (a i)) :=
  (k.subsets n time bound).filter _ (fun {_ _ _} d {_} m _ => (g.pull d).clique m)

theorem Access.test (g : Access s G) (l : Known s R) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α a) (k : Known s V) :
    Truth s (fun i => Hit.test (G i) (R i) (a i) (V i)) := by
  have C := g.rows k n time bound
  have W := l.image (fun i K => K ∩ V i) (fun {_ _ _} d {_} m _ => m.inter (k.pull d))
  have Q := (((Known.nat s 2).nmul g.verts.fcard).nmul l.card).nadd (Known.nat _ 1)
  have B := (((Small.const s 2).mul g.verts.bound).mul l.short.card).add (Small.const _ 1)
  exact C.gridFits W Q (g.verts.grid C W Q B)

end Lemmata.PerfectComm.StabGen.Time
