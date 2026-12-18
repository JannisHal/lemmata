module

public import Lemmata.PerfectComm.Deterministic.Time.Anchors
public import Lemmata.PerfectComm.Deterministic.Orientation

@[expose] public section

/-! Public log operations. Numerical exponents in these powers are
bounded by the stored length, including multiplicities. -/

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

open Lemmata.PerfectComm.Multi (demand)
variable {A : Type}

theorem hits_count (b : Bool) (x : A) (L : Logbook A) :
    (L.filter (fun t => decide (b = t.1 ∧ x ∈ t.2))).length = hits b x L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨c,D⟩
    rw [List.filter_cons,hits]
    simp only [decide_eq_true_eq]
    split <;> simp only [List.length_cons,ih] <;> omega

omit [∀ i, Fintype (α i)] in
theorem Known.hits (b : Known s e) (x : Known s v₁) (k : Known s l) :
    Known s (fun i => Weighted.hits (e i) (v₁ i) (l i)) :=
  (k.listFilter (fun i t => decide (e i = t.1 ∧ v₁ i ∈ t.2))
    (fun {_ _ _} d {_} m _ => (((b.pull d).eq m.fst).and ((x.pull d).mem m.snd)).toBool)).length.congr
      (fun _ => hits_count ..)

omit [∀ i, Fintype (α i)] in
theorem Known.hitsBound (k : Known s l) (e : I → Bool) (x : ∀ i, α i) :
    Small s (fun i => Weighted.hits (e i) (x i) (l i)) :=
  k.short.length.mono (fun _ => hits_le ..)

theorem Known.damp (h : Known s μ) (k : Known s l) (n : Known s a) (time : Small s a) :
    Known s (fun i => Iterated.damp (μ i) (a i) (l i)) := by
  apply h.domain.tabulate
  intro J t f d x m
  have K := k.pull d
  have P := ((Known.bool _ true).hits m K).nadd ((Known.bool _ false).hits m K)
  have size := (K.hitsBound (fun _ => true) x).add (K.hitsBound (fun _ => false) x)
  exact ((h.pull d).lookup m).div (((n.pull d).nmul P).pow2 ((time.pull d).mul size))

theorem Known.demand (v : Known s (fun i => (univ : Finset (α i)))) (b : Known s e)
    (k : Known s l) : Known s (fun i => Multi.demand (e i) (l i)) := by
  apply v.tabulate
  intro J t f d x m
  exact ((b.pull d).hits m (k.pull d)).half

theorem Known.powerDemand (v : Known s (fun i => (univ : Finset (α i)))) (q : Known s r)
    (b : Known s e) (k : Known s l) :
    Known s (fun i x => r i ^ Multi.demand (e i) (l i) (x : α i)) := by
  apply v.tabulate
  intro J t f d x m
  exact (q.pull d).powVar ((b.pull d).hits m (k.pull d)).half
    (((k.pull d).hitsBound _ x).mono (fun _ => Nat.div_le_self _ _))

theorem Known.powerHits (v : Known s (fun i => (univ : Finset (α i)))) (q : Known s r)
    (b : Known s e) (k : Known s l) :
    Known s (fun i x => r i ^ Weighted.hits (e i) (x : α i) (l i)) := by
  apply v.tabulate
  intro J t f d x m
  exact (q.pull d).powVar ((b.pull d).hits m (k.pull d)) ((k.pull d).hitsBound _ x)

theorem Known.mask (h : Known s μ) (k : Known s V) :
    Known s (fun i => StabGen.mask (V i) (μ i)) := by
  apply h.domain.tabulate
  intro J t f d x m
  exact Known.ite (m.mem (k.pull d)) ((h.pull d).lookup m) (Known.zero _)

theorem Known.active (h : Known s δ) (k : Known s V) :
    Known s (fun i => Plan.active (V i) (δ i)) := by
  unfold Plan.active
  apply k.filter
  intro J t f d x m _
  exact (Known.nat _ 0).nlt ((h.pull d).lookup m)

theorem Known.weight (h : Known s μ) (k : Known s ν) :
    Known s (fun i => Tests.weight (μ i) (ν i)) := by
  apply h.domain.tabulate
  intro J t f d x m
  exact ((h.pull d).lookup m).mul ((k.pull d).lookup m)

theorem Known.requests (v : Known s (fun i => (univ : Finset (α i)))) (k : Known s l)
    (b : Known s e) (x : Known s V) :
    Known s (fun i => Marked.requests (l i) (e i) (V i)) := by
  apply v.tabulate
  intro J t f d y m
  exact Known.ite (m.mem (x.pull d)) (((v.demand b k).pull d).lookup m) (Known.nat _ 0)

theorem Access.avoid (g : Access s G) (k : Known s l) :
    Known s (fun i => Marked.avoid (G i) (l i)) := by
  apply g.verts.tabulate
  intro J t f d x m
  unfold Marked.avoid
  apply (g.verts.pull d).filter
  intro K w u e y n _
  have E := e.trans d
  have aux := (k.toSet.pull E).any
    (fun j z => x (u j) ∈ z.2 ∧ y j ∈ z.2 ∧ (Weighted.color (G (f (u j))) z.1).Adj (x (u j)) (y j))
    (fun {_ _ _} b {_} p _ => ((m.pull (b.trans e)).mem p.snd).and
      (((n.pull b).mem p.snd).and (((g.pull (b.trans E)).color p.fst).adj
        (m.pull (b.trans e)) (n.pull b))))
  exact aux.congr (fun _ => by simp)

end Lemmata.PerfectComm.StabGen.Time
