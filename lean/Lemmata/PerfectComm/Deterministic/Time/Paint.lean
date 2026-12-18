module

public import Lemmata.PerfectComm.Deterministic.Time.Grid

@[expose] public section

/-! Running support minimization, then coloring by removing one color
at a time. To recover a specified color it suffices to replay a prefix
of the removals. Each replay is charged separately. -/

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

theorem shrink_succ (G : SimpleGraph A) (R : Finset (Finset A)) (b k : ℕ) (V : Finset A) :
    Hit.shrink G R b (k+1) V = Hit.shrink G R b 1 (Hit.shrink G R b k V) := by
  induction k generalizing V with
  | zero => rfl
  | succ k ih =>
    rw [Hit.shrink.eq_2 G R b V (k+1),Hit.shrink.eq_2 G R b V k]
    split
    · exact ih _
    · rw [Hit.shrink.eq_2 G R b V 0]
      split <;> first | contradiction | rfl

theorem Access.shrink (g : Access s G) (l : Known s R) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α a) (k : Known s V) :
    Known s (fun i => Hit.shrink (G i) (R i) (a i) (Fintype.card (α i)) (V i)) := by
  apply Known.iterate (fun i j => Hit.shrink (G i) (R i) (a i) j (V i))
    g.verts.fcard g.verts.bound k (g.verts.boundedSets (fun _ _ => subset_univ _) _)
  intro J t f d j _ _ prev
  have B := prev.filter
    (fun u x => Hit.test (G (f u)) (R (f u)) (a (f u))
      ((Hit.shrink (G (f u)) (R (f u)) (a (f u)) (j u) (V (f u))).erase x))
    (fun {_ _ _} b {_} m _ => (g.pull (b.trans d)).test (l.pull (b.trans d)) (n.pull (b.trans d))
      (time.pull (b.trans d)) (bound.pull (b.trans d)) ((prev.pull b).erase m))
  simp only [shrink_succ _ _ _ (j _)]
  simp only [Hit.shrink]
  exact Known.dite B.nonempty (fun b e => (prev.pull b).erase ((B.pull b).least e))
    (fun b _ => prev.pull b)

theorem Known.live (h : Known s δ) : Known s (fun i => Paint.live (δ i)) :=
  h.domain.filter _ (fun {_ _ _} d {_} m _ => (Known.nat _ 0).nlt ((h.pull d).lookup m))

theorem Access.lastColor (g : Access s G) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α a) (h : Known s δ) :
    Known s (fun i => Paint.lastColor (G i) (a i) (δ i)) := by
  have rows := g.rows h.live n time bound
  have tight := rows.filter (fun i K => (∑ x ∈ K, δ i x) = a i)
    (fun {_ _ _} d {_} m _ => ((h.pull d).onSet m).eq (n.pull d))
  exact g.shrink tight n time bound h.live

theorem Known.residual (h : Known s δ) (k : Known s V) :
    Known s (fun i => Paint.residual (δ i) (V i)) := by
  apply h.domain.tabulate
  intro J t f d x m
  exact ((h.pull d).lookup m).nsub (m.mem (k.pull d)).bit

def strip (G : SimpleGraph A) (m : ℕ) (d : A → ℕ) : ℕ → A → ℕ
  | 0 => d
  | k+1 =>
    let e := strip G m d k
    Paint.residual e (Paint.lastColor G (m-k) e)

theorem strip_le (G : SimpleGraph A) (m : ℕ) (d : A → ℕ) (k : ℕ) (x : A) :
    strip G m d k x ≤ d x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (Nat.sub_le ..).trans ih

theorem paint_eq (G : SimpleGraph A) (m : ℕ) (d : A → ℕ) {i : ℕ} (hi : i < m) :
    Paint.paint G m d i = Paint.lastColor G (i+1) (strip G m d (m-(i+1))) := by
  have aux (k : ℕ) (le : k ≤ m-(i+1)) :
      Paint.paint G m d i = Paint.paint G (m-k) (strip G m d k) i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (by omega),strip]
      rw [show m-k = (m-(k+1))+1 by omega,Paint.paint]
      simp only [ite_eq_right (by omega : i ≠ m-(k+1))]
  rw [aux (m-(i+1)) le_rfl,show m-(m-(i+1)) = i+1 by omega,Paint.paint]
  simp

theorem Access.strip (g : Access s G) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α a) (h : Known s δ) (k : Known s b) (count : Small s b) :
    Known s (fun i => Time.strip (G i) (a i) (δ i) (b i)) := by
  apply Known.iterate (fun i => Time.strip (G i) (a i) (δ i)) k count h
  · obtain ⟨c,hc⟩ := h.short
    obtain ⟨d,hd⟩ := g.verts.short
    have one := Small.const s 1
    obtain ⟨e,he⟩ := g.verts.bound.mul ((((Small.budget s d).add (Small.budget s c)).add one).add one)
    refine ⟨e,fun i j _ => ?_⟩
    apply Fits.mono _ (he i)
    apply Size.funBound (A:=α i) (hd i)
    intro x
    have up := (Fits.of_cell (Size.lookup (d:=δ i) (hc i) x)).nat_bound
    exact Fits.cell (Bits.nat ((strip_le ..).trans up)) (budget_pos ..)
  · intro J t f d j m _ prev
    have less : ∀ u, a (f u) - j u ≤ a (f u) := fun _ => Nat.sub_le ..
    exact prev.residual ((g.pull d).lastColor ((n.pull d).nsub m)
      ((time.pull d).mono less) ((bound.pull d).mono less) prev)

theorem Access.paint (g : Access s G) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α a) (h : Known s δ) (k : Known s b) (lt : ∀ i, b i < a i) :
    Known s (fun i => Paint.paint (G i) (a i) (δ i) (b i)) := by
  have K := k.nadd (Known.nat _ 1)
  have D := g.strip n time bound h (n.nsub K) (time.mono (fun _ => Nat.sub_le ..))
  exact (g.lastColor K (time.mono lt) (bound.mono lt) D).congr
    (fun i => (paint_eq _ _ _ (lt i)).symm)

theorem Access.assigned (g : Access s G) (n : Known s a) (time : Small s a)
    (bound : ChoiceBound s α a) (h : Known s δ) :
    Known s (fun i => Paint.assigned (G i) (a i) (δ i)) := by
  apply g.verts.tabulate
  intro J t f d x m
  unfold Paint.assigned
  apply ((n.rangeSet time).pull d).filter
  intro K w u e j y hj
  have a := e.trans d
  exact (m.pull e).mem ((g.pull a).paint (n.pull a) (time.pull a) (bound.pull a) (h.pull a)
    y (fun i => mem_range.mp (hj i)))

end Lemmata.PerfectComm.StabGen.Time
