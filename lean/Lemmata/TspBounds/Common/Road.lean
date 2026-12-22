module

public import Lemmata.TspBounds.Common.Cycle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lemmata.TspBounds

/-! Indexed undirected edges. Endpoint order is only storage. Positive
multiplicities give a closed spanning walk certificate when degrees are
even and the only invariant cuts are trivial. -/
noncomputable section
namespace TspCount
open Finset
variable {V E F : Type}

structure Road (V E : Type) where
  src : E → V
  dst : E → V

/-- A cyclic order is a successor permutation with a single orbit. -/
structure Tour (V : Type) where
  visit : Equiv.Perm V
  single : Single visit

def Tour.cost [Fintype V] (C : Tour V) (D : V → V → ℝ) :=
  ∑ x, D x (C.visit x)

lemma Tour.ne [Nontrivial V] (C : Tour V) (x : V) : C.visit x ≠ x := by
  intro he
  obtain ⟨y,hy⟩ := exists_ne x
  exact hy ((C.single (· = x) (fun i => by
    conv => lhs; rhs; rw [← he]
    exact C.visit.injective.eq_iff) x y).mp rfl)

namespace Road
variable (G : Road V E)

def Touches (e : E) (x y : V) :=
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

lemma Touches.symm {G : Road V E} {e : E} {x y : V} (h : G.Touches e x y) :
    G.Touches e y x := Or.symm h

def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e, G.Touches e x y
  symm := ⟨by rintro x y ⟨hn,e,h⟩; exact ⟨hn.symm,e,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma adj (e : E) (h : G.src e ≠ G.dst e) : G.graph.Adj (G.src e) (G.dst e) :=
  ⟨h,e,.inl ⟨rfl,rfl⟩⟩

def Stable (m : E → ℕ) (f : V → Prop) : Prop :=
  ∀ e, 0 < m e → (f (G.src e) ↔ f (G.dst e))

def Linked (m : E → ℕ) : Prop :=
  ∀ f, G.Stable m f → ∀ x y, f x ↔ f y

lemma Linked.connected [Nonempty V] {G : Road V E} {m : E → ℕ} (h : G.Linked m) :
    G.graph.Connected := by
  constructor
  intro x y
  have ha (e : E) : G.graph.Reachable (G.src e) (G.dst e) := by
    by_cases he : G.src e = G.dst e
    · rw [he]
    exact (G.adj e he).reachable
  exact (h (G.graph.Reachable x) (fun e _ =>
    ⟨(·.trans (ha e)),(·.trans (ha e).symm)⟩) x y).mp (.refl _)

def join (H : Road V F) : Road V (E ⊕ F) :=
  ⟨Sum.elim G.src H.src,Sum.elim G.dst H.dst⟩

def change (f : V → F) : Road F E := ⟨f ∘ G.src, f ∘ G.dst⟩

lemma stable_join (H : Road V F) (m : E ⊕ F → ℕ) (f : V → Prop) :
    (G.join H).Stable m f ↔ G.Stable (m ∘ Sum.inl) f ∧ H.Stable (m ∘ Sum.inr) f := by
  constructor
  · intro h; exact ⟨fun e => h (.inl e),fun e => h (.inr e)⟩
  · rintro ⟨a,b⟩ (e|e); exact a e; exact b e

variable [DecidableEq V]
def mark (v x : V) : ℕ := if v = x then 1 else 0

def inc (e : E) (v : V) := mark v (G.src e) + mark v (G.dst e)

variable [Fintype E]
def deg (m : E → ℕ) (v : V) := ∑ e, m e * G.inc e v

def sumCost (m : E → ℕ) (D : V → V → ℝ) := ∑ e, (m e : ℝ) * D (G.src e) (G.dst e)

structure Spanning (m : E → ℕ) : Prop where
  even : ∀ v, Even (G.deg m v)
  linked : G.Linked m

lemma deg_join [Fintype F] (H : Road V F) (m : E ⊕ F → ℕ) (v : V) :
    (G.join H).deg m v = G.deg (m ∘ Sum.inl) v + H.deg (m ∘ Sum.inr) v := by
  rw [deg,Fintype.sum_sum_type]
  rfl

omit [DecidableEq V] in
lemma sumCost_join [Fintype F] (H : Road V F) (m : E ⊕ F → ℕ) (D : V → V → ℝ) :
    (G.join H).sumCost m D = G.sumCost (m ∘ Sum.inl) D + H.sumCost (m ∘ Sum.inr) D := by
  rw [sumCost,Fintype.sum_sum_type]; rfl

lemma deg_add (m n : E → ℕ) (v : V) :
    G.deg (m+n) v = G.deg m v + G.deg n v := by
  simp [deg,add_mul,sum_add_distrib]

lemma deg_sum [Fintype F] (m : F → E → ℕ) (v : V) :
    G.deg (fun e => ∑ i, m i e) v = ∑ i, G.deg (m i) v := by
  simp only [deg,sum_mul]
  rw [sum_comm]

lemma deg_mono {m n : E → ℕ} (h : ∀ e, m e ≤ n e) (v : V) :
    G.deg m v ≤ G.deg n v := sum_le_sum fun e _ => Nat.mul_le_mul_right _ (h e)

lemma deg_at (m : E → ℕ) (e : E) (x : V) (h : G.src e = x ∨ G.dst e = x) :
    m e ≤ G.deg m x := by
  have hi : 1 ≤ G.inc e x := by
    rcases h with rfl|rfl <;> simp [inc,mark]
  exact (Nat.le_mul_of_pos_right _ hi).trans
    (single_le_sum (f := fun i => m i * G.inc i x) (fun _ _ => Nat.zero_le _) (mem_univ e))

variable [Fintype V]

lemma sum_deg (m : E → ℕ) :
    ∑ v, G.deg m v = 2 * ∑ e, m e := by
  unfold deg
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← mul_sum]
  simp [inc,mark,sum_add_distrib,mul_comm]

lemma deg_test (m : E → ℕ) (f : V → ℕ) :
    ∑ v, G.deg m v * f v = ∑ e, m e * (f (G.src e) + f (G.dst e)) := by
  simp only [deg,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← mul_sum]
  simp [inc,mark,add_mul,ite_mul,sum_add_distrib]

end Road
end TspCount
