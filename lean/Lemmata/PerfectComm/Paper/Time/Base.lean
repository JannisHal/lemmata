module

public import Lemmata.PerfectComm.Paper.Time.Step
public import Lemmata.PerfectComm.Paper.Time.Protect

@[expose] public section

/-! Compute the public choices and branch on every reply in each initial stage. -/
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

variable {E : I → ℕ}

theorem Access.firstStep (g : Access s G) (v : Known s V) (w : Known s μ) (W : Known s r)
    (z : Known s l) (n : Known s u) (k : Known s E) (tu : Small s u) (te : Small s E)
    (pow : Small s (fun i => 2^(E i+(u i+20)))) :
    Prepared s (fun i => First.step (G i) (μ i) (r i) (u i) (E i) (V i) (l i)) := by
  have B := n.nadd (Known.nat s 20)
  have tb := tu.add (Small.const _ 20)
  have h := w.floored z (Known.nat s 1) (Small.const s 1) B tb
  have H := h.mass v
  have c := Cut.known_find g h v
  have f := c.snd.fst
  have F := g.color f
  have x := c.snd.snd.fst.inter v
  have y := c.snd.snd.snd.inter v
  have flags : Known s (fun _ => (univ : Finset Bool)) :=
    (Known.flags s).congr (fun _ => by ext b; cases b <;> simp [Sharp.flags])
  unfold First.step
  dsimp only
  apply Prepared.ite ((W.div (n.pow2 tu)).lt H) _ (Prepared.done v z)
  apply Prepared.ite c.fst.isTrue
  · apply Prepared.bind (Prepared.send v f flags _)
    · intro J t u d a m _
      exact Prepared.done m.snd.fst (z.pull d)
    · intro J t u d b m _
      exact Known.ite m.isTrue (x.pull d) (y.pull d)
  · have K := k.nadd B
    have T := te.add tb
    have A := F.indexQuery f v x h H K T pow (Known.nat s 20)
      (Small.const _ 20) (Small.const _ (2^20))
    apply A.bind
    intro J t u d a m _
    exact Prepared.done m.snd.fst
      (((f.pair (F.cold h x (H.div (K.pow2 T)))).cons z).pull d)

theorem Access.firstWalk (g : Access s G) (v : Known s V) (w : Known s μ) (W : Known s r)
    (N : Known s n) (k : Known s u) (p : Known s E) (tn : Small s n) (tu : Small s u)
    (te : Small s E) (pow : Small s (fun i => 2^(E i+(u i+20))))
    (few : Few s (fun i => Paper.Base.walk (G i) (μ i) (r i) (u i) (E i) (n i) (V i) [])) :
    Prepared s (fun i => Paper.Base.walk (G i) (μ i) (r i) (u i) (E i) (n i) (V i) []) := by
  simp only [First.eq] at few ⊢
  apply Prepared.build few
  · intro small
    obtain ⟨c,hc⟩ := g.verts.short
    let S := fun i j => First.prefixTree (G i) (μ i) (r i) (u i) (E i) j (V i) []
    apply Prepared.iterate g.verts S N tn small _ (tn.logWidth (Small.budget s c))
      _ (Prepared.done v (Known.nil _ _))
    · intro J t u d j _ _ prev _
      unfold S
      simp only [First.succ]
      apply prev.bind
      intro K t' f e x y _
      have a := e.trans d
      exact (g.pull a).firstStep y.snd.fst (w.pull a) (W.pull a) y.snd.snd (k.pull a) (p.pull a)
        (tu.pull a) (te.pull a) (pow.pull a)
    · intro i
      apply monotone_nat_of_le_succ
      intro j
      unfold S
      rw [First.succ]
      exact Tree.nodes_le_bind ..
    · intro i j hj x hx
      exact Size.log (hc i) ((First.length _ _ _ _ _ _ _ _ hx).trans (by simpa using hj.le))
  · intro J t u d x n _ _
    exact Prepared.done n.snd.fst ((Known.empty _ _).pair (n.snd.fst.clipped n.snd.snd))

/-- The same program handles the main call and the lower-depth reserve call. -/
theorem Access.paperBase (g : Access s G) (v : Known s V) (w : Known s μ)
    (n : Known s u) (le : ∀ i, u i ≤ 3*s.scale i) (b : ∀ i, width (u i) ≤ s.scale i)
    (few : Few s (fun i => Paper.Base.build (G i) (u i) (V i) (μ i))) :
    Prepared s (fun i => Paper.Base.build (G i) (u i) (V i) (μ i)) := by
  have cap (i) : sparsity (u i) (width (u i))+(u i+20) ≤ 96*s.scale i := by
    have := le i; have := b i; have := s.positive i
    unfold sparsity
    omega
  have te := ((Small.const s 96).mul (Small.scale s)).mono cap
  have pow := Small.big s 96 cap
  have tu := ((Small.const s 3).mul (Small.scale s)).mono le
  have N := (Known.nat s (2^21)).nmul n
  have tn := (Small.const s (2^21)).mul tu
  have W := w.mass v
  unfold Paper.Base.build at *
  apply Prepared.cond ((Known.zero _).lt W)
  · intro J t u d pos
    apply Prepared.congr _ (fun j => (ite_eq_left (pos j)).symm)
    exact (g.pull d).firstWalk (v.pull d) (w.pull d) (W.pull d) (N.pull d) (n.pull d)
      ((n.sparsity n.width).pull d) (tn.pull d) (tu.pull d)
      ((te.pull d).mono fun _ => Nat.le_add_right _ _) (pow.pull d)
      ((few.pull d).congr (fun j => ite_eq_left (pos j)))
  · intro J t u d no
    apply Prepared.congr _ (fun j => (ite_eq_right (no j)).symm)
    exact Prepared.done (v.pull d) ((Known.empty _ _).pair (Known.nil _ _))

end Lemmata.PerfectComm.StabGen.Time
