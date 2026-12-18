module

public import Lemmata.BoundedIndependence.LPPCP.TSP.Split
public import Mathlib.Tactic.DeriveFintype

/-! A reversible strip for each variable. Each slot contains four directed
vertices G₀ P₀ P₁ G₁. Only the two ports P can make a detour through a test
vertex, and only in the direction opposite to the bit specified by that test. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.TSP

inductive Site (I : Type) where
  | cap (s : Bool)
  | guard (i : I) (s : Bool)
  | port (i : I) (s : Bool)
  deriving Fintype

abbrev Base (V I C : Type) := (V × Site I) ⊕ C
abbrev Node (V I C : Type) := Base V I C ⊕ C

/-- `V` indexes variables, `I` the slots per variable, `C` tests. The cyclic
order on slots is cut just before `first`, giving a path with two end caps. -/
structure Layout (V I C : Type) where
  order : Tour I
  first : I
  test : V → I → C
  bit : V → I → Bool

namespace Layout
variable {V I C : Type} (L : Layout V I C)

def step (s : Bool) : Equiv.Perm I := if s then L.order.val.symm else L.order.val

def start (s : Bool) : I := if s then L.order.val.symm L.first else L.first

@[simp] lemma step_flip (s : Bool) (i : I) : L.step (!s) (L.step s i) = i := by
  cases s <;> simp [step]
@[simp] lemma step_start (s : Bool) : L.step s (L.start (!s)) = L.start s := by
  cases s <;> simp [step,start]

open Classical in
def mate (i : I) (s : Bool) : Site I :=
  if i = L.start s then .cap s else .guard (L.step (!s) i) (!s)

@[simp] lemma mate_start (s : Bool) : L.mate (L.start s) s = .cap s := by simp [mate]

lemma mate_next {s : Bool} {i : I} (h : i ≠ L.start (!s)) :
    L.mate i (!s) = .guard (L.step s i) s ∧ L.mate (L.step s i) s = .guard i (!s) := by
  have he : L.step s i ≠ L.start s := by rw [← L.step_start s]; exact (L.step s).injective.ne h
  simp [mate,h,he]

abbrev base (v : V) (x : Site I) : Base V I C := .inl (v,x)
abbrev site (v : V) (x : Site I) : Node V I C := .inl (base v x)
abbrev G (v : V) (i : I) (s : Bool) : Node V I C := site v (.guard i s)
abbrev P (v : V) (i : I) (s : Bool) : Node V I C := site v (.port i s)
abbrev dock (c : C) : Node V I C := .inl (.inr c)
abbrev extra (c : C) : Node V I C := .inr c

/-- Allowed neighbors of one directed endpoint (`out = true` for a successor).
A test has a dedicated dock. Only dock-to-test arcs depend on the instance.
Transitions between caps and docks are deliberately unrestricted. -/
def ok (free : C → Prop) (out : Bool) (x y : Node V I C) : Prop :=
  match x with
  | .inl (.inl (v,.guard i s)) => y = P v i s ∨ y = site v (L.mate i s)
  | .inl (.inl (v,.port i s)) => y = G v i s ∨ y = P v i (!s) ∨
      (y = extra (L.test v i) ∧ (if out then s ≠ L.bit v i else s = L.bit v i))
  | .inr c => out = true ∨ (y = dock c ∧ free c) ∨
      ∃ v i s, y = P v i s ∧ L.test v i = c
  | _ => True

def allowed (free : C → Prop) (x y : Node V I C) := L.ok free true x y ∧ L.ok free false y x

/-- A pattern is present when every slot addressed to it sees its specified bit. -/
def present (y : V → Bool) (c : C) := ∀ v i, L.test v i = c → y v = L.bit v i

section Decode
variable {L} {free : C → Prop} (R : Routing (L.allowed free)) {v : V}

def cleanVar (v : V) := ∀ j : Site I, site v j ∉ R.bad

/-- In a clean strip every guard is traversed between its two designated neighbors. -/
lemma guard_rule (h : cleanVar R v) (i : I) (s : Bool) :
    (R.arc (G v i s) (P v i s) ∧ R.arc (site v (L.mate i s)) (G v i s)) ∨
    (R.arc (P v i s) (G v i s) ∧ R.arc (G v i s) (site v (L.mate i s))) := by
  obtain ⟨x,hx⟩ := R.incoming _ (h (.guard i s))
  obtain ⟨y,hy⟩ := R.outgoing _ (h (.guard i s))
  have hx' : x = P v i s ∨ x = site v (L.mate i s) := (R.in_ok (h _) hx).2
  have hy' : y = P v i s ∨ y = site v (L.mate i s) := (R.out_ok (h _) hy).1
  rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
  · exact (R.no_pair (h _) (h _) hx hy).elim
  · exact .inr ⟨hx,hy⟩
  · exact .inl ⟨hy,hx⟩
  · exact (R.no_pair (h _) (h _) hx hy).elim

def enters (v : V) (i : I) (s : Bool) := R.arc (G v i s) (P v i s)

lemma exits (h : cleanVar R v) (i : I) (s : Bool) :
    ¬enters R v i s ↔ R.arc (P v i s) (G v i s) := by
  constructor
  · intro hn; exact ((guard_rule R h i s).resolve_left (fun H => hn H.1)).1
  · exact fun he => R.no_pair (h _) (h _) he

/-- Both ports cannot receive from the guards: the port matching the pattern
cannot exit to the test. Dually, both cannot send to the guards. -/
lemma unique_side (h : cleanVar R v) (i : I) (s : Bool) :
    enters R v i (!s) ↔ ¬enters R v i s := by
  let b := L.bit v i
  have h₁ (ha : enters R v i b) (hb : enters R v i (!b)) : False := by
    obtain ⟨x,hx⟩ := R.outgoing _ (h (.port i b))
    have he : x = G v i b ∨ x = P v i (!b) ∨ (x = extra (L.test v i) ∧ b ≠ L.bit v i) :=
      (R.out_ok (h _) hx).1
    rcases he with rfl|rfl|he
    · exact R.no_pair (h _) (h _) ha hx
    · have hne := R.left (h _) hb hx; simp [G,site,base] at hne
    · exact he.2 rfl
  have h₂ (ha : ¬enters R v i b) (hb : ¬enters R v i (!b)) : False := by
    obtain ⟨x,hx⟩ := R.incoming _ (h (.port i (!b)))
    have he : x = G v i (!b) ∨ x = P v i b ∨ (x = extra (L.test v i) ∧ (!b) = L.bit v i) := by
      simpa only [ok,P,site,base,Bool.not_not,Bool.false_eq_true,ite_false] using (R.in_ok (h _) hx).2
    rcases he with rfl|rfl|he
    · exact hb hx
    · have hne := R.right (h _) ((exits R h i b).mp ha) hx; simp [G,site,base] at hne
    · exact Bool.not_ne_self _ he.2
  rcases (show s = b ∨ s = !b by cases s <;> cases b <;> simp) with rfl|rfl
  · tauto
  · rw [Bool.not_not]; tauto

lemma propagate (h : cleanVar R v) (i : I) (hi : i ≠ L.start true) :
    enters R v i false ↔ enters R v (L.order.val i) false := by
  obtain ⟨e₁,e₂⟩ := L.mate_next (s := false) hi
  have h₁ := guard_rule R h i true
  have h₂ := guard_rule R h (L.order.val i) false
  change L.mate i true = .guard (L.order.val i) false at e₁
  change L.mate (L.order.val i) false = .guard i true at e₂
  rw [e₁] at h₁; rw [e₂] at h₂
  have hiff := unique_side R h i false
  constructor
  · intro he
    have hl := (h₁.resolve_left (fun hh => (hiff.mp hh.1) he)).2
    exact (h₂.resolve_right (fun hh => R.no_pair (h _) (h _) hl hh.2)).1
  · intro he; by_contra hn
    have hl := (h₁.resolve_right (fun hh => (exits R h i true).mpr hh.1 (hiff.mpr hn))).2
    exact R.no_pair (h _) (h _) hl ((h₂.resolve_right (fun hh => (exits R h _ _).mpr hh.1 he)).2)

/-- The order on the slots has just one cut, so all entry sides agree. -/
lemma constant_side [Fintype I] (h : cleanVar R v) (i : I) :
    enters R v L.first false ↔ enters R v i false := by
  let p := fun j => (enters R v L.first false ↔ enters R v j false)
  apply L.order.all p _ L.first i (Iff.rfl)
  intro j hj
  by_cases he : j = L.start true
  · subst j; change _ ↔ enters R v (L.order.val (L.order.val.symm L.first)) false
    rw [Equiv.apply_symm_apply]
  · exact hj.trans (propagate R h j he)

open Classical in
def decode (v : V) : Bool := if enters R v L.first false then false else true

lemma decoded [Fintype I] (h : cleanVar R v) (i : I) : enters R v i (decode R v) := by
  unfold decode; split
  next he => exact (constant_side R h i).mp he
  next he => exact (unique_side R h i false).mpr (mt (constant_side R h i).mpr he)

/-- If the test vertex and all variables it reads are clean, then a present
pattern has no literal detour available. Its only possible entrance is its dock. -/
lemma sound [Fintype I] {c : C} (hc : extra c ∉ R.bad)
    (h : ∀ v i, L.test v i = c → cleanVar R v) (hp : L.present (decode R) c) : free c := by
  obtain ⟨x,hx⟩ := R.incoming _ hc
  have he : False ∨ (x = dock c ∧ free c) ∨ ∃ v i s, x = P v i s ∧ L.test v i = c := by
    simpa only [ok,extra,Bool.false_eq_true] using (R.in_ok hc hx).2
  rcases he with he|he|⟨v,i,s,rfl,ht⟩
  · contradiction
  · exact he.2
  have hv := h v i ht
  have hn : s ≠ L.bit v i := by
    have ho := (R.out_ok (hv (.port i s)) hx).1
    simpa [ok,site,base,G,P,extra,ht] using ho
  have heq : s = !(decode R v) := by rw [hp v i ht]; cases s <;> cases hh : L.bit v i <;> simp_all
  have ho := (exits R hv i s).mp (by rw [heq,unique_side R hv]; exact not_not.mpr (decoded R hv i))
  have hne := R.right (hv _) ho hx
  simp [G,site,extra] at hne
end Decode
end Layout
end LPPCP.TSP
