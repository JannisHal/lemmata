module

public import Lemmata.PerfectComm.Deterministic.Sharp.Frames

@[expose] public section

/-! Each of the four commands has a single implementation across levels. -/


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
variable {S : ∀ i, Saved (α i)} {Z₀ : ∀ i, State (α i)}
  {C : I → Command} {l : ∀ i, Logbook (α i)}

theorem Known.clip (h : Known s μ) (k : Known s l) (n : Known s a) (time : Small s a)
    (val : Known s b) :
    Known s (fun i => Sharp.clip (μ i) (a i) (b i) (l i)) := by
  apply h.domain.tabulate
  intro J t f d x m
  have K := k.pull d
  have P := ((Known.bool _ true).hits m K).nadd ((Known.bool _ false).hits m K)
  have size := (K.hitsBound (fun _ => true) x).add (K.hitsBound (fun _ => false) x)
  have exp := ((n.pull d).nmul P).nmin (val.pull d)
  exact ((h.pull d).lookup m).div (exp.pow2
    (((time.pull d).mul size).mono (fun _ => min_le_left ..)))

theorem Known.preciseMiddle (z : Known s Z₀) (c : Ready s α H d)
    (k : Known s a) (le : ∀ i, a i ≤ d i) :
    Known s (fun i => Precise.middle (H i) (a i) (Z₀ i)) := by
  have P := k.npow2 (c.clock.td.mono le)
  have S := c.clock.factor.mono (a:=fun i => 2^(a i))
    (fun i => Nat.pow_le_pow_right (by decide) (le i))
  have D := z.saved.snd.fst.clip z.snd.fst P S (c.discount k le)
  exact D.pair ((Known.nil _ _).pair
    ((z.saved.fst.pair (z.saved.snd.fst.pair z.snd.fst)).cons z.snd.snd.tail))

variable [∀ i, Nonempty (α i)]

theorem Access.preciseMerge (g : Access s G) (c : Ready s α H d) (k : Known s a)
    (le : ∀ i, a i ≤ d i) (u : Known s S) (v : Known s V) (x : Known s l)
    (few : Few s (fun i => Precise.merge (G i) (H i) (a i) (S i) (V i) (l i))) :
    Prepared s (fun i => Precise.merge (G i) (H i) (a i) (S i) (V i) (l i)) := by
  have P := c.plan k le
  have Q := u.snd.fst.unitWeight u.fst
  unfold Precise.merge at *
  apply Prepared.split ((Known.zero _).lt (u.snd.fst.mass u.fst)) few
  · intro J t f r b
    exact (g.pull r).both (P.pull r) (v.pull r) (Q.pull r) ((x.append u.snd.snd).pull r) b
  · intro J t f r _
    exact Prepared.done (v.pull r) (Known.nil _ _)

theorem Access.preciseDispatch (g : Access s G) (c : Ready s α H d) (k : Known s C)
    (le : ∀ i, (C i).2 ≤ d i) (v : Known s V) (z : Known s Z₀)
    (few : Few s (fun i => Precise.dispatch (G i) (H i) (C i) (V i) (Z₀ i))) :
    Prepared s (fun i => Precise.dispatch (G i) (H i) (C i) (V i) (Z₀ i)) := by
  unfold Precise.dispatch at *
  apply Prepared.split (k.fst.eq (Known.nat _ 0)) few
  · intro J t f r B
    apply Prepared.build B
    · have R := c.pull r
      exact (g.pull r).seed (v.pull r) (z.fst.pull r) R.clock.km R.first.1
        ((Known.nat _ 2).nmul R.kh) R.clock.tm R.first.2 ((Small.const _ 2).mul R.th) R.powerSeed
    · intro K w u b x n _ _
      have E := b.trans r
      exact Prepared.done n.snd.fst ((z.fst.pull E).pair (n.snd.snd.pair (z.snd.snd.pull E)))
  · intro J t f r B
    apply Prepared.split ((k.fst.pull r).eq (Known.nat _ 1)) B
    · intro K w u b _
      exact Prepared.done (v.pull (b.trans r)) ((v.enter z).pull (b.trans r))
    · intro K w u b B'
      have E := b.trans r
      apply Prepared.split ((k.fst.pull E).eq (Known.nat _ 2)) B'
      · intro P p j M _
        have L := M.trans E
        exact Prepared.done (v.pull L) ((z.preciseMiddle c k.snd le).pull L)
      · intro P p j M B''
        have L := M.trans E
        apply Prepared.build B''
        · exact (g.pull L).preciseMerge (c.pull L) (k.snd.pull L) (fun _ => le _)
            (z.saved.pull L) (v.pull L) (z.snd.fst.pull L)
        · intro Q a i H x n _ _
          have U := H.trans L
          exact Prepared.done n.snd.fst
            ((z.saved.snd.fst.pull U).pair (n.snd.snd.pair (z.snd.snd.tail.pull U)))

end Lemmata.PerfectComm.StabGen.Time
