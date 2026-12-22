module

public import Lemmata.TspBounds.Common.Supply
public import Lemmata.TspBounds.Common.Chain
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Three colours, each with n lists. A list consists of l blocks of
three switches (one hub, two leaves). Each block occupies six layers.
The two paired slots of each leaf trace one edge of a six-cycle on
the layers, with an independent shuffle inside each layer. -/
noncomputable section
namespace TspWeighted
open Finset TspCount FixedHost.Rank

abbrev Color := Fin 3
abbrev Phase := Bool × Fin 3
abbrev Level (l : ℕ) := Fin l × Phase
abbrev Row (l n : ℕ) := Level l × Fin n
abbrev Name (n : ℕ) := Color × Fin n
abbrev Block (l n : ℕ) := Name n × Fin l
abbrev Switch (l n : ℕ) := Block l n × Fin 3
abbrev Slot (l n : ℕ) := Block l n × Phase
abbrev Root (l n : ℕ) := Name n × Fin (l+1)
abbrev Leaf (l n : ℕ) := Block l n × Bool
abbrev Key (l n : ℕ) := Root l n ⊕ Leaf l n
abbrev Seed (l n : ℕ) := Cube (Key l n)
abbrev Twists (l n : ℕ) := Cube (Switch l n)
abbrev Shuffles (l n : ℕ) := Level l → Equiv.Perm (Fin n)
abbrev Wiring (l n : ℕ) := Color → Shuffles l n

variable {l n : ℕ}

lemma level_card (l : ℕ) : Fintype.card (Level l) = 6*l := by
  simp [Level,Phase,mul_comm]
lemma row_card (l n : ℕ) : Fintype.card (Row l n) = 6*l*n := by
  rw [Fintype.card_prod,level_card,Fintype.card_fin]
lemma name_card (n : ℕ) : Fintype.card (Name n) = 3*n := by simp [Name,Color]
lemma switch_card (l n : ℕ) : Fintype.card (Switch l n) = 9*l*n := by
  simp [Switch,Block,Name,Color]; ring

/-- Single, first paired, second paired. -/
def place (c : Color) (a : Phase) : Phase :=
  (if c = 1 ∧ a.2 = 2 then !a.1 else a.1, a.2 + c)

def recover (c : Color) (p : Phase) : Phase :=
  (if c = 1 ∧ p.2 - c = 2 then !p.1 else p.1, p.2 - c)

def alloc (c : Color) : Equiv.Perm Phase where
  toFun := place c
  invFun := recover c
  left_inv := (by decide +kernel : ∀ c q, recover c (place c q) = q) c
  right_inv := (by decide +kernel : ∀ c q, place c (recover c q) = q) c

def leaf (a : Bool) : Fin 3 := if a then 2 else 1

def root (b : Block l n) (a : Bool) : Root l n :=
  (b.1,if a then b.2.succ else b.2.castSucc)

def endpoints (j : Switch l n) : Key l n × Key l n :=
  if j.2 = 0 then (.inl (root j.1 false),.inl (root j.1 true))
  else (.inl (root j.1 (decide (j.2 = 2))),.inr (j.1,decide (j.2 = 2)))

def control (s : Slot l n) : Key l n :=
  if s.2.2 = 0 then .inl (root s.1 s.2.1) else .inr (s.1,s.2.1)

def owner : Key l n → Name n := Sum.elim Prod.fst (fun a => a.1.1)

def twist (y : Seed l n) (j : Switch l n) :=
  decide (j.2 ≠ 0) ^^ y (endpoints j).1 ^^ y (endpoints j).2

def activity (y : Seed l n) (s : Slot l n) := y (control s) ^^ decide (s.2.2 = 2)

lemma twist_hub (y : Seed l n) (b : Block l n) :
    twist y (b,0) = (y (.inl (root b false)) ^^ y (.inl (root b true))) := by
  simp [twist,endpoints]

lemma twist_leaf (y : Seed l n) (b : Block l n) (a : Bool) :
    twist y (b,leaf a) = (!y (.inl (root b a)) ^^ y (.inr (b,a))) := by
  cases a <;> simp [twist,endpoints,leaf]

lemma endpoints_owner (j : Switch l n) :
    owner (endpoints j).1 = j.1.1 ∧ owner (endpoints j).2 = j.1.1 := by
  unfold endpoints; split <;> exact ⟨rfl,rfl⟩

lemma control_owner (s : Slot l n) : owner (control s) = s.1.1 := by
  unfold control; split <;> rfl

/-- Row coordinate of the indicated slot. -/
def site (w : Wiring l n) (s : Slot l n) : Row l n :=
  let t := (s.1.2,alloc s.1.1.1 s.2)
  (t,w s.1.1.1 t s.1.1.2)

def label (w : Wiring l n) (p : Port (Row l n)) : Name n :=
  (p.2,(w p.2 p.1.1).symm p.1.2)

def slots (w : Wiring l n) : Slot l n ≃ Port (Row l n) where
  toFun s := (site w s,s.1.1.1)
  invFun p := ((label w p,p.1.1.1),(alloc p.2).symm p.1.1.2)
  left_inv s := by simp [site,label]
  right_inv p := by simp [site,label]

lemma separate (w : Wiring l n) : Separate (label w) :=
  fun _ _ _ h => congrArg Prod.fst h

def rowBits (w : Wiring l n) (y : Seed l n) (p : Port (Row l n)) :=
  activity y ((slots w).symm p)

def check (w : Wiring l n) (y : Seed l n) (r : Row l n) :=
  rowBits w y (r,0) ^^ rowBits w y (r,1) ^^ rowBits w y (r,2)

abbrev Clean (w : Wiring l n) := {y : Seed l n // ∀ r, check w y r = false}

lemma at_site (w : Wiring l n) (y : Seed l n) (s : Slot l n) :
    rowBits w y (site w s,s.1.1.1) = activity y s :=
  congrArg (activity y) ((slots w).symm_apply_apply s)

end TspWeighted
