module

public import Lemmata.PerfectComm.Deterministic.Sharp.Initial
public import Lemmata.PerfectComm.Deterministic.Sharp.Compute
public import Lemmata.PerfectComm.Deterministic.Time.Base

@[expose] public section

/-! Generating the complete initial tree, including interrupted runs. -/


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
variable {l : ∀ i, Logbook (α i)} {δ : ∀ i, α i → ℕ}
  {m d n E : I → ℕ} {C : ∀ i, Sharp.Choice (α i)}

variable {A : Type} [Fintype A] [Codec A]

theorem tick_length (G : SimpleGraph A) (m e : ℕ) (μ : A → ℝ)
    (V : Finset A) (l : Logbook A) (len : l.length ≤ m)
    {x : List ℕ × Tree.Leaf A (Logbook A)} (hx : x ∈ (Seed.tick G m e μ V l).tips) :
    x.2.2.length ≤ m := by
  unfold Seed.tick at hx
  dsimp only at hx
  split at hx
  next act =>
    generalize Sharp.select G (Sharp.normalize (damp μ 1 l) V) V = c at hx
    unfold Seed.act at hx
    dsimp only at hx
    split at hx
    · obtain ⟨y,_,z,hz,rfl⟩ := Tree.tip_bind hx
      rw [Tree.tips,mem_singleton] at hz
      rw [hz]
      exact len
    · obtain ⟨y,_,z,hz,rfl⟩ := Tree.tip_bind hx
      rw [Tree.tips,mem_singleton] at hz
      rw [hz]
      exact act.1
  next =>
    rw [Tree.tips,mem_singleton] at hx
    rw [hx]; exact len

theorem seed_length (G : SimpleGraph A) (m e : ℕ) (μ : A → ℝ)
    (j : ℕ) (V : Finset A) (l : Logbook A) (len : l.length ≤ m)
    {x : List ℕ × Tree.Leaf A (Logbook A)} (hx : x ∈ (Seed.walk G m e μ j V l).tips) :
    x.2.2.length ≤ m := by
  induction j generalizing V l x with
  | zero =>
    rw [Seed.walk,Tree.tips,mem_singleton] at hx
    rw [hx]; exact len
  | succ j ih =>
    rw [Seed.walk] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Tree.tip_bind hx
    exact ih (x:=z) _ _ (tick_length _ _ _ _ _ _ len hy) hz

theorem Known.normalize (h : Known s μ) (k : Known s V) :
    Known s (fun i => Sharp.normalize (μ i) (V i)) := by
  have B : Known s (fun _ => Sharp.total) := by simpa [Sharp.total] using Known.real _ 8388608
  apply h.domain.tabulate
  intro J t u d x n
  exact Known.ite (n.mem (k.pull d))
    ((((h.pull d).lookup n).mul (B.pull d)).div ((h.mass k).pull d)) (Known.zero _)

namespace Access

theorem act (g : Access s G) (v : Known s V) (h : Known s μ) (r : Known s l)
    (c : Known s C) (k : Known s E) (time : Small s E) (pow : Small s (fun i => 2^(E i))) :
    Prepared s (fun i => Seed.act (G i) (E i) (V i) (μ i) (l i) (C i)) := by
  let f := c.snd.fst
  let F := g.color f
  let X := c.snd.snd.fst
  let Y := c.snd.snd.snd
  unfold Seed.act
  dsimp only
  apply Prepared.ite c.fst.isTrue
  · apply Prepared.bind (Prepared.send v f (Known.flags s) _)
    · intro J t u d x n _
      exact Prepared.done n.snd.fst (r.pull d)
    · intro J t u d b m _
      exact Known.ite m.isTrue (X.pull d) (Y.pull d)
  · have q := (h.mass v).div (k.pow2 time)
    apply (F.highQuery f v h (X.inter v) q k time pow).bind
    intro J t u d x n _
    exact Prepared.done n.snd.fst (((f.pair (F.cold h (X.inter v) q)).cons r).pull d)

theorem tick (g : Access s G) (v : Known s V) (h : Known s μ) (r : Known s l)
    (N : Known s m) (k : Known s E) (time : Small s (fun i => E i+m i))
    (pow : Small s (fun i => 2^(E i+m i))) :
    Prepared s (fun i => Seed.tick (G i) (m i) (E i) (μ i) (V i) (l i)) := by
  have u := h.damp r (Known.nat _ 1) (Small.const _ 1)
  have cond := (r.length.nlt N).and ((Known.zero _).lt (u.mass v))
  exact Prepared.ite cond (g.act v u r (g.select (u.normalize v) v) (k.nadd N) time pow)
    (Prepared.done v r)

theorem seed (g : Access s G) (v : Known s V) (h : Known s μ)
    (N : Known s m) (k : Known s E) (a : Known s n)
    (tN : Small s m) (tE : Small s E) (tn : Small s n)
    (pow : Small s (fun i => 2^(E i+m i)))
    (few : Few s (fun i => Seed.build (G i) (m i) (E i) (n i) (V i) (μ i))) :
    Prepared s (fun i => Seed.build (G i) (m i) (E i) (n i) (V i) (μ i)) := by
  obtain ⟨c,hc⟩ := g.verts.short
  let S := fun i j => Seed.walk (G i) (m i) (E i) (μ i) j (V i) []
  apply Prepared.iterate g.verts S ((Known.nat s 8388608).nmul a)
    ((Small.const s 8388608).mul tn) few _ (tN.logWidth (Small.budget s c))
    _ (Prepared.done v (Known.nil _ _))
  · intro J t u r j _ _ prev _
    unfold S
    simp only [Seed.succ]
    apply prev.bind
    intro K w f d x b _
    have q := d.trans r
    exact (g.pull q).tick b.snd.fst (h.pull q) b.snd.snd (N.pull q) (k.pull q)
      ((tE.add tN).pull q) (pow.pull q)
  · intro i
    apply monotone_nat_of_le_succ
    intro j
    unfold S
    rw [Seed.succ]
    exact Tree.nodes_le_bind ..
  · intro i j _ x hx
    exact Size.log (hc i) (seed_length _ _ _ _ _ _ _ (by simp) hx)

end Access
end Lemmata.PerfectComm.StabGen.Time
