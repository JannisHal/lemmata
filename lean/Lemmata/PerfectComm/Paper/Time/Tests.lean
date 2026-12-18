module

public import Lemmata.PerfectComm.Paper.Det.Tree
public import Lemmata.PerfectComm.Paper.Time.Build
public import Lemmata.PerfectComm.Deterministic.Sharp.HalveTime

@[expose] public section

/-! Generating the final name tests and the independent call on the reserve. -/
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
open Paper.Det (Final)
variable {ρ : ∀ i, Paper.Report (α i)}

theorem Access.discard (g : Access s G) (v : Known s V) (b : Known s U) :
    Known s (fun i => Final.discard (G i) (V i) (U i)) :=
  Known.ite b.nonempty ((v.diff b).diff (g.shadow v b)) (Known.empty _ _)

theorem Access.nameTest (g : Access s G) (f : Known s e) (v : Known s V) (x : Known s X) :
    Prepared s (fun i => Final.test (G i) (e i) (V i) (X i)) := by
  have b : Known s (fun i => !(e i)) :=
    (f.isTrue.not.toBool).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp
  have flags : Known s (fun _ => (univ : Finset Bool)) :=
    (Known.flags s).congr (fun _ => by ext b; cases b <;> simp [Sharp.flags])
  unfold Final.test
  apply Prepared.bind (Prepared.send v f (x.choicesConst 1) _)
  · intro J t u d y n _
    have P := ((g.color b).pull d).discard n.snd.fst n.snd.snd
    apply Prepared.bind (Prepared.send n.snd.fst (b.pull d) (flags.pull d) _)
    · intro K w v r z m _
      exact Prepared.done m.snd.fst (Known.unitVal _)
    · intro K w v r z m _
      exact Known.ite m.isTrue (P.pull r) (n.snd.snd.pull r)
  · intro J t u d y n _
    exact ((x.pull d).diff n).union (((g.color f).pull d).discard (v.pull d) n)

theorem Access.checks (g : Access s G) (v : Known s V) (z : Known s l)
    (few : Few s (fun i => Final.checks (G i) (l i) (V i) ())) :
    Prepared s (fun i => Final.checks (G i) (l i) (V i) ()) := by
  let S := fun i j => Final.checks (G i) ((l i).take j) (V i) ()
  have full (i) : S i (l i).length = Final.checks (G i) (l i) (V i) () := by simp [S]
  apply Prepared.congr _ full
  apply Prepared.iterate g.verts S z.length z.short.length (few.congr fun i => (full i).symm)
    _ (Small.const s 0) (fun _ _ _ _ _ => Fits.nil _)
    (Prepared.done v (Known.unitVal _))
  · intro J t f r j n lt prev _
    have K := (z.pull r).get n lt
    apply Prepared.congr _ (fun i => (Final.succ (lt i) _ _).symm)
    apply prev.bind
    intro W w u d x m _
    exact (g.pull (d.trans r)).nameTest (K.fst.pull d) m.snd.fst (K.snd.pull d)
  · intro i
    apply monotone_nat_of_le_succ
    intro j
    unfold S
    by_cases h : j < (l i).length
    · rw [Final.succ h]
      exact Tree.nodes_le_bind ..
    · rw [List.take_of_length_le (not_lt.mp h),List.take_of_length_le (by omega)]

theorem Access.finishBoth (g : Access s G) (h : Chart s α d u) (v : Known s V) (p : Known s ρ)
    (few : Few s (fun i => Final.finishBoth (G i) (logLength (α i)) (V i) (ρ i))) :
    Prepared s (fun i => Final.finishBoth (G i) (logLength (α i)) (V i) (ρ i)) := by
  have x := v.diff p.fst
  have J := g.verts.fcard.digits.digits
  have N := (Known.nat s 3).nmul J
  have white := g.verts.constant (Known.one _)
  unfold Final.finishBoth at *
  simp only [protect_eq] at few ⊢
  apply Prepared.build few
  · intro n
    exact Prepared.shielded x (g.paperBase p.fst white N
      (fun i => Nat.mul_le_mul_left _ (h.log_bound i))
      (fun i => (h.profile i).reserve_width.trans (h.log_bound i)) n.unshield)
  · intro K t f d y m _ B
    apply Prepared.build B ((g.pull d).checks (m.snd.fst.union (x.pull d)) (p.snd.pull d))
    intro W w u e z n _ C
    exact (g.pull (e.trans d)).checks n.snd.fst (m.snd.snd.snd.pull e) C

end Lemmata.PerfectComm.StabGen.Time
