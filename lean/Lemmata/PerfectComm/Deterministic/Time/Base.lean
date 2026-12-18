module

public import Lemmata.PerfectComm.Deterministic.Time.Prepared
public import Lemmata.PerfectComm.Deterministic.Time.Rodl
public import Lemmata.PerfectComm.Deterministic.Time.Tests
public import Lemmata.PerfectComm.Deterministic.Finish

@[expose] public section

/-! Generating the base stage and the two final messages. -/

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

variable {A : Type} [Fintype A] [Codec A]

def logWidth (n c : ℕ) := n*(1+c*(c+1)+1+1)

theorem Size.log {n c : ℕ} {l : Logbook A} (h : Size (Finset.univ : Finset A) c)
    (len : l.length ≤ n) : Size l (logWidth n c) := by
  apply Fits.mono _ (Nat.mul_le_mul_right _ len)
  apply Size.list
  intro t _
  exact Size.pair (Size.bool _ (by decide)) (Size.univ h _)

theorem Small.logWidth (n : Small s a) (c : Small s b) :
    Small s (fun i => Time.logWidth (a i) (b i)) := by
  have one := Small.const s 1
  exact n.mul (((one.add (c.mul (c.add one))).add one).add one)

theorem step_length (G : SimpleGraph A) (d e : ℕ) (V : Finset A) (μ : A → ℝ)
    {x : List ℕ × Tree.Leaf A (Logbook A)} (hx : x ∈ (Base.step G d e V μ).tips) :
    x.2.2.length ≤ 1 := by
  unfold Base.step at hx
  split at hx
  · obtain ⟨y,_,z,hz,rfl⟩ := Tree.tip_bind hx
    rw [Tree.tips,mem_singleton] at hz
    rw [hz]
    exact le_rfl
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]
    exact Nat.zero_le _

theorem base_length (G : SimpleGraph A) (d m k : ℕ) (V : Finset A) (μ : A → ℝ)
    {x : List ℕ × Tree.Leaf A (Logbook A)} (hx : x ∈ (Base.run G d m k V μ).tips) :
    x.2.2.length ≤ k := by
  induction k generalizing x with
  | zero =>
    rw [Base.run,Tree.tips,mem_singleton] at hx
    rw [hx]; exact le_rfl
  | succ k ih =>
    rw [Base.run] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Tree.tip_bind hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Tree.tip_bind hz
    rw [Tree.tips,mem_singleton] at hv
    rw [hv]
    change (u.2.2 ++ y.2.2).length ≤ k+1
    rw [List.length_append,add_comm]
    exact Nat.add_le_add (ih hy) (step_length _ _ _ _ _ hu)

theorem Known.unitVal (s : World I) : Known s (fun _ => ()) := Seen.blank s

namespace Access

theorem highQuery (g : Access s G) (f : Known s e) (k : Known s V) (h : Known s μ)
    (l : Known s U) (q : Known s r) (n : Known s a) (time : Small s a)
    (pow : Small s (fun i => 2^(a i))) :
    Prepared s (fun i => High.query (G i) (e i) (V i) (μ i) (U i) (r i) (a i)) := by
  have P := g.high h l q (n.npow2 time) pow
  apply Prepared.send k f P
  intro J t u d x m _
  exact ((g.hot h l q).pull d).diff m

theorem baseStep (g : Access s G) (d : ℕ) (n : Known s a) (time : Small s a)
    (pow : Small s (fun i => 2^(a i))) (k : Known s V) (h : Known s μ) :
    Prepared s (fun i => Base.step (G i) d (a i) (V i) (μ i)) := by
  have W := h.mass k
  have T := g.weakPick h k d
  have b := g.side h T
  have F := g.color b
  have q := W.div (n.pow2 time)
  unfold Base.step
  dsimp only
  apply Prepared.ite ((Known.zero s).lt W)
  · apply (F.highQuery b k h T q n time pow).bind
    intro J t f r y m _
    exact Prepared.done m.snd.fst ((b.pair (F.cold h T q)).singletonList.pull r)
  · exact Prepared.done k (Known.nil _ _)

theorem base (g : Access s G) (d : ℕ) (n : Known s a) (time : Small s a)
    (pow : Small s (fun i => 2^(260*a i))) (k : Known s V) (h : Known s μ)
    (few : Few s (fun i => Base.run (G i) d (a i) (a i) (V i) (μ i))) :
    Prepared s (fun i => Base.run (G i) d (a i) (a i) (V i) (μ i)) := by
  obtain ⟨c,hc⟩ := g.verts.short
  have E := (Known.nat s 260).nmul n
  have M := (Small.const s 260).mul time
  apply Prepared.iterate g.verts (fun i j => Base.run (G i) d (a i) j (V i) (μ i)) n time few
    _ (time.logWidth (Small.budget s c)) _ (Prepared.done k (Known.nil _ _))
  · intro J t f u j _ _ prev _
    simp only [Base.run.eq_2]
    apply prev.bind
    intro K w v b x m _
    have H := b.trans u
    have D := (h.pull H).damp m.snd.snd (Known.nat _ 4) (Small.const _ 4)
    apply ((g.pull H).baseStep d (E.pull H) (M.pull H) (pow.pull H) m.snd.fst D).bind
    intro P q y l z zK _
    exact Prepared.done zK.snd.fst (zK.snd.snd.append (m.snd.snd.pull l))
  · intro i
    apply monotone_nat_of_le_succ
    intro j
    rw [Base.run.eq_2]
    exact Tree.nodes_le_bind ..
  · intro i j hj x hx
    exact Size.log (hc i) ((base_length _ _ _ _ _ _ hx).trans hj.le)

theorem finish (g : Access s G) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α (fun i => 2*a i)) (k : Known s V) (h : Known s l) :
    Prepared s (fun i => Finish.finish (G i) (a i) (V i) (l i)) := by
  have F := Known.bool s false
  have D := k.inter (h.lane F).flat
  have K := k.subsets n time (bound.mono (fun _ => by omega))
  unfold Finish.finish
  apply Prepared.bind
  · apply Prepared.send k F K
    intro J t f d x m _
    exact (D.pull d).diff m
  · intro J t f d x m _
    have T := (Known.nat s 2).nmul n
    have B := (Small.const s 2).mul time
    have C := (g.pull d).rows m.snd.fst (T.pull d) (B.pull d) (bound.pull d)
    dsimp only
    apply Prepared.bind
    · apply Prepared.send m.snd.fst (Known.bool _ true) C
      intro K w u e y yk _
      exact (m.snd.fst.pull e).diff yk
    · intro K w u e y yk _
      exact Prepared.done yk.snd.fst (Known.unitVal _)

end Access
end Lemmata.PerfectComm.StabGen.Time
