module

public import Lemmata.PerfectComm.Deterministic.Time.Logs
public import Lemmata.PerfectComm.Deterministic.Time.Sample
public import Lemmata.PerfectComm.Deterministic.Time.Paint

@[expose] public section

/-! Generating the class of tests, the discount factors and the
per-color weights. Only a finite history is read. -/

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
variable {m : I → ℕ} {uH : ∀ i, ℕ → Finset (α i)} {codes : ∀ i, Tests.Code (α i) (m i)}

def hist {A : Type} (m : ℕ) (u : ℕ → Finset A) : Fin m → Finset A := fun j => u j.val

def retrieve {A : Type} {m : ℕ} (u : Fin m → Finset A) (j : ℕ) :=
  if e : j < m then u ⟨j,e⟩ else ∅

theorem hist_retrieve {A : Type} {m : ℕ} (u : Fin m → Finset A) :
    hist m (retrieve u) = u := by
  funext j
  simp [hist,retrieve]

omit [∀ i, Fintype (α i)] in
theorem Known.histExtend (h : Known s (fun i => hist (m i) (uH i))) (k : Known s a) (l : Known s V) :
    Known s (fun i => hist (m i) (Sweep.extend (uH i) (a i) (V i))) := by
  apply h.domain.tabulate
  intro J t f d j n
  exact Known.ite (n.finVal.eq (k.pull d)) (l.pull d) ((h.pull d).lookup n)

theorem Access.blocked (g : Access s G) (h : Known s (fun i => hist (m i) (uH i)))
    (k : Known s a) (time : Small s a) (le : ∀ i, a i ≤ m i) (x : Known s v₁) :
    Known s (fun i => Sweep.blocked (G i) (uH i) (a i) (v₁ i)) := by
  unfold Sweep.blocked
  apply (k.rangeSet time).filter
  intro J t f d j n hj
  have K : Known t (fun u => uH (f u) (j u)) :=
    (h.pull d).lookup (n.fin (fun u => (mem_range.mp (hj u)).trans_le (le _)))
  apply K.any
  intro K w u e y yk _
  exact (g.pull (e.trans d)).adj yk (x.pull (e.trans d))

theorem Access.weights (g : Access s G) (h : Known s (fun i => hist (m i) (uH i)))
    (k : Known s a) (time : Small s a) (le : ∀ i, a i ≤ m i)
    (p : Known s μ) (q : Known s r) (l : Known s R) :
    Known s (fun i => Sweep.weights (G i) (μ i) (r i) (R i) (uH i) (a i)) := by
  apply g.verts.tabulate
  intro J t f d x n
  have B := (g.pull d).blocked (h.pull d) (k.pull d) (time.pull d) (fun _ => le _) n
  have C := ((l.pull d).lookup n).diff (B.inter ((k.rangeSet time).pull d))
  exact ((p.pull d).lookup n).mul ((q.pull d).powVar C.card C.short.card)

theorem Known.members (l : Known s R) (k : Known s a) :
    Known s (fun i => Sweep.members (R i) (a i)) :=
  l.domain.filter _ (fun {_ _ _} d {_} m _ => (k.pull d).mem ((l.pull d).lookup m))

def AllCodes (s : World I) (α : I → Type) [∀ i, Fintype (α i)] [∀ i, Codec (α i)]
    (m : I → ℕ) : Prop :=
  Known s (fun i => (univ : Finset (Tests.Code (α i) (m i))))

theorem AllCodes.pull (h : AllCodes s α m) (d : Refines t s f) :
    AllCodes t (fun j => α (f j)) (fun j => m (f j)) :=
  Known.pull (u:=fun i => (univ : Finset (Tests.Code (α i) (m i)))) h d

theorem all_codes_aux {u : I → ℕ} (v : Known s (fun i => (univ : Finset (α i)))) (n : Known s m)
    (time : Small s m) (K : Known s u) (B : Small s u) (bound : ChoiceBound s α u)
    (size : Small s (fun i => (m i * (Fintype.card (α i)+1)^(u i)+1)^m i)) :
    Known s (fun i => (univ : Finset (Fin (m i) → ↥(choices (univ : Finset (α i)) (u i))))) := by
  have C := (v.subsets K B bound).univSubtype
  apply (n.univFin time).univFun C
  apply size.mono
  intro i
  rw [Fintype.card_fin,Fintype.card_coe]
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  simpa only [card_univ] using choices_size (univ : Finset (α i)) (u i)

theorem AllCodes.of_bound (v : Known s (fun i => (univ : Finset (α i)))) (n : Known s m)
    (time : Small s m) (bound : ChoiceBound s α (fun i => 4*m i+12))
    (size : Small s (fun i =>
      (m i * (Fintype.card (α i)+1)^(4*m i+12)+1)^m i)) : AllCodes s α m := by
  have K := ((Known.nat s 4).nmul n).nadd (Known.nat s 12)
  have B := ((Small.const s 4).mul time).add (Small.const s 12)
  exact all_codes_aux v n time K B bound size

theorem Known.decode (k : Known s codes) :
    Known s (fun i => hist (m i) (Tests.decode (codes i))) := by
  apply k.domain.tabulate
  intro J t f d j n
  exact ((k.pull d).lookup n).val.congr (fun _ => by simp [hist,Tests.decode])

theorem Access.testClass (g : Access s G) (all : AllCodes s α m)
    (n : Known s m) (time : Small s m) (q : Known s r) (p : Known s μ) (l : Known s δ) :
    Known s (fun i => Tests.test (G i) (r i) (μ i) (δ i) (m i)) := by
  unfold AllCodes at all
  apply all.tabulate
  intro J t f d c z
  apply (g.verts.pull d).tabulate
  intro K w u e x k
  have E := e.trans d
  have B := (g.pull E).blocked (z.decode.pull e) (n.pull E) (time.pull E)
    (fun _ => le_rfl) k
  have R := (((n.rangeSet time).pull E).diff B)
  have P := (((l.pull E).lookup k).nmin R.card)
  exact ((p.pull E).lookup k).mul ((q.pull E).powVar P
    (R.short.card.mono (fun _ => min_le_right ..)))

end Lemmata.PerfectComm.StabGen.Time
