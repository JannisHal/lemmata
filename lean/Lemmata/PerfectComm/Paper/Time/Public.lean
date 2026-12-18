module

public import Lemmata.PerfectComm.Paper.Time.Generator

@[expose] public section

/-! The public-choices estimate of Lemma detmerge. Even generating the entire decision tree of all merge calls from the graph fits this budget. -/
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

lemma budget_le {n L J d u : ℕ} (h : Profile L J d u)
    (pos : 2 ≤ n) (le : L = digits n) (eq : J = digits L) (c : ℕ) :
    2^(c * (L*J^2)) ≤ n^((2*c)*(listSize u)^2) := by
  have two : 2^L ≤ n^2 := by
    rw [le,digits,pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) pos
  have sm : J ≤ listSize u := by have := h.u_low; unfold listSize; omega
  rw [show c*(L*J^2) = L*(c*J^2) by ring,pow_mul]
  apply (Nat.pow_le_pow_left two _).trans
  rw [← pow_mul,← mul_assoc]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm _))

/-- Uniform in the level, the merged lists and both the weights and graph.
All inputs are accessible within the same charged time model. -/
theorem merge_choices [∀ i, Nonempty (α i)] (g : Access s G) (h : Chart s α d u)
    (k : Known s j) (lt : ∀ i, j i < d i)
    (v : Known s V) (w : Known s μ) (y : Known s Y) (z : Known s l)
    (pg : ∀ i, Perfect (G i)) (pos : ∀ i, 2 ≤ Fintype.card (α i))
    (ready : ∀ i, Merge.Ready (G i) (μ i) (V i) (listSize (u i)) (2^j i)
      (progress (u i) (j i)) (sparsity (progress (u i) (j i)) (width (u i))) (Y i) (l i)) :
    ∃ (p : Prog) (C : ℕ), ∀ i,
      let T := Det.run (params (u i) (logLength (α i)) (j i)) (G i) (Y i)
        (StabGen.unit (μ i) (V i)) (l i)
      Run p (s.input i) (enc T.records) ((Fintype.card (α i))^(C*(listSize (u i))^2)) := by
  obtain ⟨p,c,hc⟩ := (g.refineLists h k lt v w y z pg ready).known.seen
  refine ⟨p,2*c,fun i => (hc i).mono ?_⟩
  rw [budget,h.scale,rowscale]
  exact budget_le (h.profile i) (pos i) rfl rfl c

/-- No auxiliary data needs to be provided. Construct all public tests and
leaf records of the last stage, including all its recursive calls. -/
theorem public_choices :
    ∃ (p : Prog) (C : ℕ), ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), Perfect G → 2 ≤ n →
      (let L := digits n
       let J := digits L
       let d := Schedule.depth L J
       let u := Schedule.start L d
       28 ≤ J →
         Run p (graphInput G) (enc (Det.build G J u d univ Finish.white).records)
           (n^(C*(listSize u)^2))) := by
  let I := {i : Instance // 2 ≤ i.n ∧ 28 ≤ digits (digits i.n)}
  let f : I → Instance := Subtype.val
  let _ : ∀ i : I, Nonempty (Fin (f i).n) := fun i => ⟨⟨0,(f i).pos⟩⟩
  have g := access.pull (inputs.restrict f)
  have h := chart g.verts (fun i => by rw [Fintype.card_fin]; rfl)
    (fun i => by rw [logLength,length,Fintype.card_fin]; exact i.property.2)
  obtain ⟨p,c,hc⟩ := (g.paperBuild h (fun i => (f i).perfect)).known.seen
  refine ⟨p,2*c,?_⟩
  intro n _ G pg pos L J d u big
  let i : I := ⟨⟨n,G,by omega,pg⟩,pos,big⟩
  have out := hc i
  simp only [length,logLength,Fintype.card_fin] at out
  exact out.mono (budget_le (Schedule.profile (Schedule.digits_ge_one _) big) pos rfl rfl c)

end Lemmata.PerfectComm.StabGen.Time
