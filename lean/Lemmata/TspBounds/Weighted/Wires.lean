module

public import Lemmata.TspBounds.Weighted.Charge

@[expose] public section

namespace Lemmata.TspBounds

/-! Exterior wiring. There are k+1 hubs per list, k links along the
chain in each copy and two links between copies for each list. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k l n : ℕ}

abbrev Node (l n : ℕ) := Bool × Switch l n
abbrev City (l n : ℕ) := Point (Node l n)
abbrev Mid (k n : ℕ) := Bool × Name n × Fin k
abbrev Loose (n : ℕ) := Name n × Bool
abbrev Branch (l n : ℕ) := Bool × Leaf l n
abbrev Triangle (l n : ℕ) := Bool × Port (Row l n)
abbrev Wire (k n : ℕ) := Mid k n ⊕ Loose n ⊕ Branch (k+1) n ⊕ Triangle (k+1) n
abbrev Edge (k n : ℕ) := City (k+1) n ⊕ Wire k n

def hub (i : Node l n) := decide (i.2.2 = 0)
def lift (t : Twists l n) (i : Node l n) := t i.2
def name (i : Node l n) : Name n := i.2.1.1

def H (b : Bool) (p : Block l n) (r : Fin 6) : City l n := ((b,p,0),r)
def F (b : Bool) (p : Block l n) (a : Bool) (r : Fin 6) : City l n := ((b,p,leaf a),r)

def arm (c : Color) : Fin 6 := if c = 0 then 2 else if c = 1 then 5 else 3
def endSlot (b : Bool) (s : Slot l n) := F b s.1 s.2.1 (arm s.2.2)
def contact (w : Wiring l n) (b : Bool) (p : Port (Row l n)) := endSlot b ((slots w).symm p)
def rim (k : ℕ) (b : Bool) (v : Name n) (a : Bool) : City (k+1) n :=
  if a then H b (v,Fin.last k) 5 else H b (v,0) 0

def middle (k n : ℕ) : Road (City (k+1) n) (Mid k n) where
  src z := H z.1 (z.2.1,z.2.2.castSucc) 5
  dst z := H z.1 (z.2.1,z.2.2.succ) 0

def ends (k n : ℕ) : Road (City (k+1) n) (Loose n) where
  src z := rim k false z.1 z.2
  dst z := rim k true z.1 z.2

def branches (l n : ℕ) : Road (City l n) (Branch l n) where
  src z := H z.1 z.2.1 (if z.2.2 then 3 else 2)
  dst z := F z.1 z.2.1 z.2.2 0

def triangles (w : Wiring l n) : Road (City l n) (Triangle l n) where
  src z := contact w z.1 z.2
  dst z := contact w z.1 (z.2.1,z.2.2+1)

def wires (w : Wiring (k+1) n) : Road (City (k+1) n) (Wire k n) :=
  (middle k n).join ((ends k n).join ((branches (k+1) n).join (triangles w)))

def mid (b : Bool) (v : Name n) (j : Fin k) : Wire k n := .inl (b,v,j)
def loose (k : ℕ) (v : Name n) (a : Bool) : Wire k n := .inr (.inl (v,a))
def branch (b : Bool) (p : Block (k+1) n) (a : Bool) : Wire k n := .inr (.inr (.inl (b,p,a)))
def tri (b : Bool) (p : Port (Row (k+1) n)) : Wire k n := .inr (.inr (.inr (b,p)))

lemma slot_contact (w : Wiring l n) (b) (s : Slot l n) :
    contact w b (site w s,s.1.1.1) = endSlot b s :=
  congrArg (endSlot b) ((slots w).symm_apply_apply s)

lemma contact_name (w : Wiring l n) (b) (p : Port (Row l n)) :
    name (contact w b p).1 = label w p := rfl

lemma rim_name (k : ℕ) (b) (v : Name n) (a) : name (rim k b v a).1 = v := by
  cases a <;> rfl

lemma wires_separate (w : Wiring (k+1) n) (e) : ((wires w).src e).1 ≠ ((wires w).dst e).1 := by
  rcases e with ⟨b,v,j⟩|⟨v,a⟩|⟨b,p,a⟩|⟨b,r,c⟩
  · intro h
    have hh : j.castSucc = j.succ := congrArg (fun z : Node _ _ => z.2.1.2) h
    have := congrArg Fin.val hh
    simp at this
  · cases a <;> exact fun h => Bool.false_ne_true (congrArg Prod.fst h)
  · intro h
    have hh : (0 : Fin 3) = leaf a := congrArg (fun z : Node _ _ => z.2.2) h
    cases a <;> contradiction
  · intro h
    have hh : c = c+1 := congrArg (fun z : Node _ _ => (name z).1) h
    fin_cases c <;> contradiction

def physical (w : Wiring (k+1) n) (t : Twists (k+1) n) : Road (City (k+1) n) (Edge k n) :=
  ((cycle6 _).change (turn (lift t))).join (wires w)

lemma physical_eq (w : Wiring (k+1) n) (t : Twists (k+1) n) :
    physical w t = (circuit ((wires w).change (turn (lift t)))).change (turn (lift t)) := by
  unfold physical circuit
  simp only [Road.change,Road.join]
  congr 1 <;> funext e <;> cases e <;> simp [turn_twice]

end TspWeighted
