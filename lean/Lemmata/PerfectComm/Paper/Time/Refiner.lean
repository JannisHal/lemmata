module

public import Lemmata.PerfectComm.Paper.Time.Bounds

@[expose] public section

/-! Output size and running time of the new public choices in the deterministic merge. -/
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

omit [∀ i, Codec (α i)] [∀ i, Fintype (α i)] in
theorem Few.checked {β : I → Type} {T : ∀ i, Tree (α i) (β i)}
    {Q : ∀ i, Finset (α i) → β i → Prop}
    (h : ∀ i, Checked (G i) (V i) (a i) (T i) (Q i))
    (cap : ∀ i, a i ≤ c*s.scale i) : Few s T := by
  have B := ((Small.const s c).mul (Small.scale s)).mono cap
  exact ((B.add (Small.const _ 1)).mul (Small.big s c cap)).mono
    (fun i => (h i).size.2.2.2)

lemma cost_mono (u : ℕ) : Monotone (Det.cost u) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Det.cost.eq_2]
  omega

omit [∀ i, Codec (α i)] in
theorem Chart.cost (h : Chart s α d u) (i : I) (r : ℕ) (le : r ≤ d i) :
    Det.cost (u i) r ≤ 2^28*s.scale i := by
  have cap := Det.total_le (h.profile i) (Schedule.digits_bound _)
  rw [h.scale,rowscale,← mul_assoc]
  exact ((cost_mono _ le).trans (Nat.le_add_right _ _)).trans cap

omit [∀ i, Codec (α i)] in
theorem Chart.power (h : Chart s α d u) (le : ∀ i, j i ≤ d i) :
    Small s (fun i => 2^(j i)) :=
  (Small.scale s).mono fun i => by
    have := (h.profile i).growth (le i)
    have := (Det.progress_le (h.profile i) (le i)).trans (Nat.mul_le_mul_left 4 (h.length_bound i))
    omega

variable [∀ i, Nonempty (α i)]

/-- A single algorithm for all levels. Its input consists of the graph and
the public data at the end of the two calls of the previous stage. -/
theorem Access.refineLists (g : Access s G) (h : Chart s α d u)
    (k : Known s j) (lt : ∀ i, j i < d i)
    (v : Known s V) (w : Known s μ) (y : Known s Y) (z : Known s l)
    (pg : ∀ i, Perfect (G i))
    (ready : ∀ i, Merge.Ready (G i) (μ i) (V i) (listSize (u i)) (2^j i)
      (progress (u i) (j i)) (sparsity (progress (u i) (j i)) (width (u i))) (Y i) (l i)) :
    Prepared s (fun i => Det.run (params (u i) (logLength (α i)) (j i)) (G i) (Y i)
      (StabGen.unit (μ i) (V i)) (l i)) := by
  apply g.detRun (h.plan g.verts k lt) y (w.unitWeight v) z
  let price (i : I) := Det.price (listSize (u i)) (2^j i) (progress (u i) (j i)) (width (u i))
    (sparsity (progress (u i) (j i+1)) (width (u i)))
  have cap (i) : price i ≤ 2^28*s.scale i := by
    have le := h.cost i (j i+1) (lt i)
    rw [Det.cost.eq_2] at le
    exact (Nat.le_add_left _ _).trans le
  have red (i) := Det.reduces (t':=progress (u i) (j i+1))
    (e':=sparsity (progress (u i) (j i+1)) (width (u i))) (pg i)
    (by have := (h.profile i).u_pos; unfold listSize; omega : 1 ≤ listSize (u i))
    (by unfold sparsity; omega) (Schedule.width_bound _) (Schedule.digits_bound _)
    (Schedule.digits_bound _) (Det.sample_scale (h.profile i) (lt i).le)
    (Nat.le_of_succ_le ((h.profile i).growth (lt i).le)) (Det.k_scale (h.profile i) (lt i).le)
    ((h.profile i).step (lt i).le).le _ _ _ _ (ready i)
  exact Few.checked red cap

end Lemmata.PerfectComm.StabGen.Time
