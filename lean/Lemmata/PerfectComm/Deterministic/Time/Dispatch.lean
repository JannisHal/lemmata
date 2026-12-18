module

public import Lemmata.PerfectComm.Deterministic.Time.Control

@[expose] public section

/-! Running one instruction at all leaves. The work bound is uniform
over all positions, commands and input sizes. -/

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
variable {l : ∀ i, Logbook (α i)} {δ : ∀ i, α i → ℕ} {R : ∀ i, α i → Finset ℕ}

variable {m d : I → ℕ} {S : ∀ i, Saved (α i)} {Z₀ : ∀ i, State (α i)}
  {C : I → Command} {T T' : ∀ i, Tree (α i) (β i)}

omit [∀ i, Fintype (α i)] in
theorem Prepared.split [∀ i, Decidable (p i)]
    (h : Truth s p) (few : Few s (fun i => if p i then T i else T' i))
    (yes : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      Few t (fun j => T (f j)) → Prepared t (fun j => T (f j)))
    (no : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      Few t (fun j => T' (f j)) → Prepared t (fun j => T' (f j))) :
    Prepared s (fun i => if p i then T i else T' i) := by
  apply Prepared.cond h
  · intro J t f r e
    have eq (j : J) : (if p (f j) then T (f j) else T' (f j)) = T (f j) := ite_eq_left (e j)
    exact (yes r ((few.pull r).congr eq)).congr (fun j => (eq j).symm)
  · intro J t f r e
    have eq (j : J) : (if p (f j) then T (f j) else T' (f j)) = T' (f j) := ite_eq_right (e j)
    exact (no r ((few.pull r).congr eq)).congr (fun j => (eq j).symm)

variable [∀ i, Nonempty (α i)]

theorem Access.merge (g : Access s G) (c : Clock s α m d) (k : Known s a) (le : ∀ i, a i ≤ d i)
    (u : Known s S) (v : Known s V) (x : Known s l)
    (few : Few s (fun i => Time.merge (G i) (m i) (a i) (S i) (V i) (l i))) :
    Prepared s (fun i => Time.merge (G i) (m i) (a i) (S i) (V i) (l i)) := by
  have P := c.plan k le
  have Q := u.snd.fst.unitWeight u.fst
  unfold Time.merge at *
  apply Prepared.split ((Known.zero _).lt (u.snd.fst.mass u.fst)) few
  · intro J t f r b
    exact (g.pull r).both (P.pull r) (v.pull r) (Q.pull r) ((x.append u.snd.snd).pull r) b
  · intro J t f r _
    exact Prepared.done (v.pull r) (Known.nil _ _)

theorem Access.dispatch (g : Access s G) (h : ℕ) (c : Clock s α m d) (k : Known s C)
    (le : ∀ i, (C i).2 ≤ d i) (v : Known s V) (z : Known s Z₀)
    (few : Few s (fun i => Time.dispatch (G i) h (m i) (C i) (V i) (Z₀ i))) :
    Prepared s (fun i => Time.dispatch (G i) h (m i) (C i) (V i) (Z₀ i)) := by
  unfold Time.dispatch at *
  apply Prepared.split (k.fst.eq (Known.nat _ 0)) few
  · intro J t f r B
    apply Prepared.build B
    · exact (g.pull r).base h (c.km.pull r) (c.tm.pull r) (c.base.pull r) (v.pull r) (z.fst.pull r)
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
        have pow := c.factor.mono (a:=fun i => 2^(C i).2)
          (fun i => Nat.pow_le_pow_right (by decide) (le i))
        exact Prepared.done (v.pull L) ((z.middle k.snd (c.td.mono le) pow).pull L)
      · intro P p j M B''
        have L := M.trans E
        apply Prepared.build B''
        · exact (g.pull L).merge (c.pull L) (k.snd.pull L) (fun _ => le _)
            (z.saved.pull L) (v.pull L) (z.snd.fst.pull L)
        · intro Q a i H x n _ _
          have U := H.trans L
          exact Prepared.done n.snd.fst
            ((z.saved.snd.fst.pull U).pair (n.snd.snd.pair (z.snd.snd.tail.pull U)))

end Lemmata.PerfectComm.StabGen.Time
