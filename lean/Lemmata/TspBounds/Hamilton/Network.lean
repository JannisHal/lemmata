module

public import Lemmata.TspBounds.Hamilton.Draw
public import Lemmata.TspBounds.Common.Cycle

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The wire permutation, its list orbits and the affine words read on
the clean columns. Bits at unmarked rows are always in canonical row order. -/
noncomputable section
namespace Hamilton
open Finset TspCount Row FixedHost
open FixedHost.Rank (Cube evaluate translate UniformTo IndependentTo translate_uniform)
open scoped BigOperators

variable {I V : Type}

structure Network (I V : Type) where
  name : Port I → V
  sep : Separate name
  next : Equiv.Perm (Port I)
  different : ∀ p, (next p).1 ≠ p.1
  same : ∀ p, name (next p) = name p
  orbit : ∀ f : Port I → Prop, (∀ p, f (next p) ↔ f p) →
    ∀ p q, name p = name q → (f p ↔ f q)
  hasTurn : ∀ v, ∃ p, name p = v ∧ p.2 ≠ 2
  phase : Cube (Port I)
  change : ∀ p, phase (next p) = (phase p ^^ decide (p.2 ≠ 2))
  a : I → Bool
  s : I → Bool
  start : Cube I

def gather (z : Cube (Port I)) (i : I) : Bits := (z (i,0),z (i,1),z (i,2))

namespace Network
variable (P : Network I V)

def flips (b : Cube I) (i : I) : Bits := orient (P.a i) (P.s i) (b i)
def incoming (u : Cube V) : Cube (Port I) := fun p => P.phase p ^^ u (P.name p)
def pattern (b : Cube I) (z : Cube (Port I)) (i : I) :=
  plugs (P.flips b i) (gather z i) (gather (z ∘ P.next) i)

lemma advance (u : Cube V) (p : Port I) :
    P.incoming u (P.next p) = (P.incoming u p ^^ decide (p.2 ≠ 2)) := by
  simp only [incoming,P.same,P.change]
  rw [Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm (decide _)]

lemma clean_step (u : Cube V) (i : I) :
    gather (P.incoming u ∘ P.next) i = step (gather (P.incoming u) i) := by
  simp [gather,P.advance,step]

variable [DecidableEq V]

def yes : Cube V → Cube I := translate (labels P.name) (fun i => encode (gather P.phase i))
def no : Cube V → Cube I := translate (labels P.name) P.start

lemma parity_three (f : Fin 3 → Bool) :
    parity univ f = (f 0 ^^ f 1 ^^ f 2) := by
  rw [parity,Fin.sum_univ_three]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> decide

lemma yes_at (u : Cube V) (i : I) :
    P.yes u i = encode (gather (P.incoming u) i) := by
  unfold yes Rank.translate evaluate labels
  have hh : parity (univ.image fun c => P.name (i,c)) u =
      parity univ (fun c => u (P.name (i,c))) := by
    rw [parity,parity,sum_image (P.sep i).injOn]
  rw [hh,parity_three]
  simp only [gather,incoming,encode]
  exact (by decide +kernel : ∀ a b c x y z : Bool, ((a ^^ b ^^ c) ^^ (x ^^ y ^^ z)) =
    ((a ^^ x) ^^ (b ^^ y) ^^ (c ^^ z))) _ _ _ _ _ _

lemma clean_at (u : Cube V) (i : I) :
    ∃ x y z, (x ^^ y ^^ z) = false ∧
      P.pattern (P.yes u) (P.incoming u) i = clean x y z := by
  rw [pattern,flips,P.yes_at,P.clean_step]
  have h := clean_word (P.a i) (P.s i) (gather (P.incoming u) i)
  exact ⟨_,_,_,h.2,h.1⟩

lemma uniform [Fintype V] {d : ℕ} (h : IndependentTo (labels P.name) d) :
    UniformTo P.no d ∧ UniformTo P.yes d :=
  ⟨translate_uniform h _,translate_uniform h _⟩

def rowCost [Fintype I] (v : Cube V) (z : Cube (Port I)) :=
  ∑ i, price (P.pattern (P.no v) z i)

end Network

namespace Layout
variable {n d K : ℕ} (A : Layout n d K)

def rows := Sum.elim A.ω A.τ
def names := named A.rows
def advance : Equiv.Perm (Level steps) := cycle finSumFinEquiv

def index : Port (Place steps n) ≃ Level steps × Lane n where
  toFun p := (p.1.1,A.names p)
  invFun z := ((z.1,((A.rows z.1).symm z.2).1),((A.rows z.1).symm z.2).2)
  left_inv p := by simp [names,named]
  right_inv p := by simp [names,named]

def next : Equiv.Perm (Port (Place steps n)) :=
  (A.index.trans (Equiv.prodCongr advance (Equiv.refl _))).trans A.index.symm

lemma next_index (p) : A.index (A.next p) = (advance p.1.1,A.names p) := by
  rw [next,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

lemma different (p) : (A.next p).1 ≠ p.1 := by
  intro h
  have he : (A.next p).1.1 = advance p.1.1 := congrArg Prod.fst (A.next_index p)
  exact cycle_ne finSumFinEquiv (by unfold steps tails; omega) p.1.1
    (he.symm.trans (congrArg Prod.fst h))

lemma on_list (f : Port (Place steps n) → Prop) (h : ∀ p, f (A.next p) ↔ f p)
    (p q) (he : A.names p = A.names q) : f p ↔ f q := by
  let g (i : Level steps) := f (A.index.symm (i,A.names p))
  have hg (i) : g (advance i) ↔ g i := by
    have hu := h (A.index.symm (i,A.names p))
    simpa only [next,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,g]
      using hu
  have h₁ : g p.1.1 = f p := congrArg f (A.index.symm_apply_apply p)
  have h₂ : g q.1.1 = f q := by unfold g; rw [he]; exact congrArg f (A.index.symm_apply_apply q)
  rw [← h₁,← h₂]
  exact single_cycle finSumFinEquiv g hg _ _

lemma turns (v) : ∃ p, A.names p = v ∧ p.2 ≠ 2 := by
  obtain ⟨i,hi⟩ := A.closed.changes v
  refine ⟨A.index.symm (.inr i,v),congrArg Prod.snd
    (A.index.apply_symm_apply (.inr i,v)),?_⟩
  exact of_decide_eq_true hi

lemma phases : ∃ b : Cube (Port (Place steps n)),
    ∀ p, b (A.next p) = (b p ^^ decide (p.2 ≠ 2)) := by
  have hh (v : Lane n) : (∑ i, (turn (A.rows i) v).toNat) % 2 = 0 := by
    rw [Fintype.sum_sum_type]
    exact A.closed.wrap v
  choose b hb using fun v => integrate finSumFinEquiv (fun i => turn (A.rows i) v) (hh v)
  refine ⟨fun p => b (A.index p).2 (A.index p).1,fun p => ?_⟩
  dsimp only
  rw [A.next_index]
  change b (A.names p) (advance p.1.1) = (b (A.names p) p.1.1 ^^ decide (p.2 ≠ 2))
  rw [advance,hb,turn,names,named,Equiv.symm_apply_apply]

def read (r : Label steps n) : Place steps n → Bits
  | (.inl j,i) => r (j,i)
  | (.inr _,_) => (false,false,false)

def net : Network (Place steps n) (Lane n) where
  name := A.names
  sep := separated _
  next := A.next
  different := A.different
  same p := congrArg Prod.snd (A.next_index p)
  orbit := A.on_list
  hasTurn := A.turns
  phase := A.phases.choose
  change := A.phases.choose_spec
  a i := (read A.r i).1
  s i := (read A.r i).2.2
  start i := (read A.r i).1 ^^ (read A.r i).2.1

end Layout
end Hamilton
