module

public import Lemmata.PerfectComm.Deterministic.Time.Search

@[expose] public section

/-! Running the deterministic sampler. The bit bound on a weight after
k updates is k times a bound on the individual factors. This additive
estimate matters because the number of updates grows with the input. -/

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
variable [∀ i, Fintype (β i)] [∀ i, Nonempty (α i)]
  {B : ∀ i, α i → Finset (α i)} {H : ∀ i, β i → α i → ℝ}
  {W : ∀ i, Finset (α i) × (β i → ℝ)}

variable {A T : Type} [Fintype A] [Fintype T] [Nonempty A] [Codec A]

theorem sample_bits (B : A → Finset A) (H : T → A → ℝ) (ρ : ℝ) {c d : ℕ}
    (pr : Bits ρ c) (ph : ∀ j x, Bits (H j x) d) (k : ℕ) (j : T) :
    Bits ((Sample.run B H ρ k).2 j) (k*(c+d+1)) := by
  induction k with
  | zero => exact Bits.one _
  | succ k ih =>
    rw [Sample.run,Nat.succ_mul]
    dsimp only
    apply ih.mul
    rw [← Nat.zero_add (c+d)]
    exact (Bits.one 0).add (pr.mul (ph ..))

omit [∀ i, Fintype (β i)] [∀ i, Nonempty (α i)] in
theorem Known.mean (h : Known s μ) (k : Known s ν) :
    Known s (fun i => StabGen.mean (μ i) (ν i)) :=
  h.domain.sum _ (fun {_ _ _} d {_} m _ => ((h.pull d).lookup m).mul ((k.pull d).lookup m))

namespace Known

theorem samplePick (b : Known s B) (h : Known s H) (k : Known s W) :
    Known s (fun i => Sample.pick (B i) (H i) (W i)) := by
  have P := b.domain.diff (k.fst.biUnion B (fun {_ _ _} d {_} m _ => (b.pull d).lookup m))
  unfold Sample.pick
  apply P.minReal _ (b.domain.least (fun _ => univ_nonempty))
  intro J t f d x m
  apply (h.domain.pull d).sum
  intro K w u e j l _
  have E := e.trans d
  exact ((k.snd.pull E).lookup l).mul (((h.pull E).lookup l).lookup (m.pull e))

theorem sampleRun (b : Known s B) (h : Known s H) (q : Known s r) (n : Known s a) (time : Small s a) :
    Known s (fun i => Sample.run (B i) (H i) (r i) (a i)) := by
  apply Known.iterate (fun i => Sample.run (B i) (H i) (r i)) n time
    ((Known.empty s α).pair (h.domain.constant (Known.one _)))
  · obtain ⟨c,hc⟩ := q.short.bits
    obtain ⟨d,hd⟩ := h.short
    obtain ⟨e,he⟩ := b.domain.short
    obtain ⟨f,hf⟩ := h.domain.short
    have Hbits (i : I) (j : β i) (x : α i) : Bits (H i j x) (budget s d i) :=
      Fits.of_cell (Size.lookup (Size.lookup (d:=H i) (hd i) j) x)
    have one := Small.const s 1
    have M := (time.mul (((Small.budget s c).add (Small.budget s d)).add one)).add one
    have V := (Small.budget s e).mul ((Small.budget s e).add one)
    obtain ⟨t,ht⟩ := (V.add (h.domain.bound.mul ((((Small.budget s f).add M).add one).add one))).add one
    refine ⟨t,fun i j hj => ?_⟩
    apply Fits.mono _ (ht i)
    apply Size.pair (Size.univ (he i) _)
    apply Size.funBound (A:=β i) (hf i)
    intro x
    exact Fits.cell ((sample_bits _ _ _ (hc i) (Hbits i) j x).mono
      ((Nat.mul_le_mul_right _ hj.le).trans (Nat.le_succ _))) (Nat.succ_pos _)
  · intro J t f d j _ _ prev
    have v := (b.pull d).samplePick (h.pull d) prev
    simp only [Sample.run.eq_2]
    apply (v.insert prev.fst).pair
    apply (h.domain.pull d).tabulate
    intro K w u e x m
    have E := e.trans d
    exact ((prev.snd.pull e).lookup m).mul ((Known.one _).add
      ((q.pull E).mul (((h.pull E).lookup m).lookup (v.pull e))))

theorem empirical (b : Known s B) (h : Known s H) (q : Known s r) (n : Known s a) (time : Small s a) :
    Known s (fun i => Sample.empirical (B i) (H i) (r i) (a i)) := by
  apply b.domain.tabulate
  intro J t f d y m
  unfold Sample.empirical
  apply Known.div _ (n.cast.pull d)
  apply ((n.rangeSet time).pull d).sum
  intro K w u e j k hj
  have E := e.trans d
  have prev := (b.pull E).sampleRun (h.pull E) (q.pull E) k
    ((time.pull E).mono (fun i => (mem_range.mp (hj i)).le))
  have v := (b.pull E).samplePick (h.pull E) prev
  exact Known.ite (v.eq (m.pull e)) (Known.one _) (Known.zero _)

omit [∀ i, Nonempty (α i)] in
theorem signed (p : Known s μ) (h : Known s H) :
    Known s (fun i => Sample.signed (μ i) (H i)) := by
  apply ((Known.univBool _).univProd h.domain).tabulate
  intro J t f d y m
  have F := (h.pull d).lookup m.snd
  have avg := (p.pull d).mean F
  apply (p.domain.pull d).tabulate
  intro K w u e x k
  have v := (F.pull e).lookup k
  exact Known.ite (m.fst.isTrue.pull e) (v.sub (avg.pull e)) ((avg.pull e).sub v)

theorem measure (p : Known s μ) (b : Known s B) (h : Known s H) (q : Known s r)
    (n : Known s a) (time : Small s a) :
    Known s (fun i => Sample.measure (μ i) (B i) (r i) (a i) (H i)) :=
  b.empirical (p.signed h) q n time

theorem points (p : Known s μ) (b : Known s B) (h : Known s H) (q : Known s r)
    (n : Known s a) (time : Small s a) :
    Known s (fun i => Sample.points (μ i) (B i) (r i) (a i) (H i)) :=
  (b.sampleRun (p.signed h) q n time).fst

end Known
end Lemmata.PerfectComm.StabGen.Time
