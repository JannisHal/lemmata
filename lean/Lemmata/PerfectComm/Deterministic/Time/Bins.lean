module

public import Lemmata.PerfectComm.Deterministic.Time.Search
public import Lemmata.PerfectComm.Deterministic.Boundary

@[expose] public section

/-! Generating the packed common-neighbor classes. We compile the
recursive bundling routine to a forward loop with an accumulator. -/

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

variable {A : Type} [Codec A]

def packState (d : A → ℝ) (q : ℝ) (S : Finset (Finset A)) :
    ℕ → Finset (Finset A) × Finset (Finset A)
  | 0 => (S,∅)
  | k+1 =>
    let z := packState d q S k
    if q ≤ Weighted.mass (Weighted.mass d) z.1 then
      let C := Bins.takeBin d q z.1
      (z.1 \ C,insert (C.biUnion id) z.2)
    else z

theorem packState_bound (d : A → ℝ) (q : ℝ) (S : Finset (Finset A)) (k : ℕ) :
    (packState d q S k).1 ⊆ S ∧ (packState d q S k).2.card ≤ k := by
  induction k with
  | zero => simp [packState]
  | succ k ih =>
    rw [packState]
    dsimp only
    split
    · exact ⟨sdiff_subset.trans ih.1,(card_insert_le ..).trans (Nat.add_le_add_right ih.2 _)⟩
    · exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩

theorem packState_eq (d : A → ℝ) (q : ℝ) (S : Finset (Finset A)) (k m : ℕ) :
    Bins.bundle d q (k+m) S =
      (packState d q S k).2 ∪ Bins.bundle d q m (packState d q S k).1 := by
  induction k generalizing m with
  | zero => simp [packState]
  | succ k ih =>
    rw [show k.succ+m = k+(m+1) by omega,ih,packState,Bins.bundle]
    dsimp only
    split
    · simp [union_insert]
    next e =>
      cases m with
      | zero => rfl
      | succ m => rw [Bins.bundle,ite_eq_right e]

omit [∀ i, Fintype (α i)] in
theorem Known.flat (h : Known s L) : Known s (fun i => (L i).biUnion id) :=
  h.biUnion _ (fun {_ _ _} _ {_} k _ => k)

theorem Known.sumMass (h : Known s μ) (k : Known s L) :
    Known s (fun i => Weighted.mass (Weighted.mass (μ i)) (L i)) :=
  k.sum (fun i => Weighted.mass (μ i)) (fun {_ _ _} d {_} m _ => (h.pull d).mass m)

theorem Known.bin (h : Known s μ) (q : Known s r) (k : Known s L) :
    Known s (fun i => Bins.takeBin (μ i) (r i) (L i)) := by
  have B := k.filter (fun i C => r i < Weighted.mass (μ i) C)
    (fun {_ _ _} d {_} m _ => (q.pull d).lt ((h.pull d).mass m))
  exact Known.dite B.nonempty (fun d e => ((B.pull d).least e).singleton)
    (fun d _ => (k.pull d).trim (q.pull d) _
      (fun {_ _ _} l {_} m => (h.pull (l.trans d)).mass m))

theorem Known.packState (h : Known s μ) (q : Known s r) (k : Known s L) (n : Known s a)
    (time : Small s a) :
    Known s (fun i => Time.packState (μ i) (r i) (L i) (a i)) := by
  apply Known.iterate (fun i => Time.packState (μ i) (r i) (L i)) n time
    (k.pair (Known.empty s _))
  · obtain ⟨c,hc⟩ := h.domain.short
    obtain ⟨d,hd⟩ := k.short
    have B := Small.budget s c
    have D := Small.budget s d
    have N := Small.const s 1
    obtain ⟨e,he⟩ := ((D.mul (D.add N)).add (time.mul ((B.mul (B.add N)).add N))).add N
    refine ⟨e,fun i j hj => ?_⟩
    have b := packState_bound (μ i) (r i) (L i) j
    exact (Size.pair (Size.subset (hd i) b.1)
      ((Size.set (S:=(Time.packState (μ i) (r i) (L i) j).2) (fun x _ =>
        Size.univ (hc i) x)).mono (Nat.mul_le_mul_right _ (b.2.trans hj.le)))).mono (he i)
  · intro J t f d j _ _ prev
    have C := (h.pull d).bin (q.pull d) prev.fst
    exact Known.ite ((q.pull d).le ((h.pull d).sumMass prev.fst))
      ((prev.fst.diff C).pair (C.flat.insert prev.snd)) prev

theorem Known.bundle (h : Known s μ) (q : Known s r) (k : Known s L) (n : Known s a)
    (time : Small s a) :
    Known s (fun i => Bins.bundle (μ i) (r i) (a i) (L i)) := by
  have out := h.packState q k n time
  apply (out.snd.union out.fst.flat.singleton).congr
  intro i
  exact (packState_eq (μ i) (r i) (L i) (a i) 0).symm

theorem Access.collect (g : Access s G) (h : Known s μ) (q : Known s r) (n : Known s a)
    (time : Small s a) (x : Known s X) (y : Known s Y) (z : Known s Z) :
    Known s (fun i => Bins.collect (G i) (μ i) (r i) (a i) (X i) (Y i) (Z i)) := by
  have pairs := (x.product y).filter (fun i t => (G i).Adj t.1 t.2)
    (fun {_ _ _} d {_} k _ => (g.pull d).adj k.fst k.snd)
  exact h.bundle q (pairs.image (fun i t => Sides.joint (G i) (Z i) t.1 t.2)
    (fun {_ _ _} d {_} k _ => (g.pull d).joint (z.pull d) k.fst k.snd)) n time

end Lemmata.PerfectComm.StabGen.Time
