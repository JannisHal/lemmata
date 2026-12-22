module

public import Lemmata.TspBounds.Weighted.Triangles

@[expose] public section

namespace Lemmata.TspBounds

/-! Read the exterior degrees in physical coordinates. The test-function
identity also verifies that no undeclared edge hits a switch port. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k n : ℕ}

def hubPins (m : Wire k n → ℕ) (b : Bool) (p : Block (k+1) n) : Six :=
  ![upper m b p.1 p.2.castSucc,0,m (branch b p false),m (branch b p true),0,
    upper m b p.1 p.2.succ]

def leafPins (w : Wiring (k+1) n) (m : Wire k n → ℕ) (b : Bool) (p : Block (k+1) n)
    (a : Bool) : Six :=
  ![m (branch b p a),0,atSlot w m b (p,a,0),atSlot w m b (p,a,2),0,atSlot w m b (p,a,1)]

def pins (w : Wiring (k+1) n) (m : Wire k n → ℕ) (i : Node (k+1) n) : Six :=
  if i.2.2 = 0 then hubPins m i.1 i.2.1 else leafPins w m i.1 i.2.1 (decide (i.2.2 = 2))

lemma pins_leaf (w : Wiring (k+1) n) (m : Wire k n → ℕ) (b p a) :
    pins w m (b,p,leaf a) = leafPins w m b p a := by cases a <;> rfl

lemma pins_block (w : Wiring (k+1) n) (m : Wire k n → ℕ) (f : City (k+1) n → ℕ)
    (b : Bool) (p : Block (k+1) n) :
    (∑ j, ∑ r, pins w m (b,p,j) r * f ((b,p,j),r)) =
      upTerm m f b p + downTerm m f b p + rowTerm w m f b p := by
  rw [Fin.sum_univ_three]
  change (∑ r, hubPins m b p r * f (H b p r)) +
    (∑ r, leafPins w m b p false r * f (F b p false r)) +
    (∑ r, leafPins w m b p true r * f (F b p true r)) = _
  simp [sum_six,hubPins,leafPins,upTerm,downTerm,rowTerm,Fin.sum_univ_three,arm]
  ring

lemma pins_test (w : Wiring (k+1) n) (m : Wire k n → ℕ) (f : City (k+1) n → ℕ) :
    (∑ v : City (k+1) n, pins w m v.1 v.2 * f v) = half (wires w) m f := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,wire_test]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun p _ => pins_block w m f b p

theorem exterior_eq (w : Wiring (k+1) n) (m : Wire k n → ℕ) (i : Node (k+1) n) :
    exterior (wires w) m i = pins w m i := by
  funext r
  let f (z : City (k+1) n) := if z = (i,r) then 1 else 0
  have he := ((wires w).deg_test m f).trans (pins_test w m f).symm
  simpa [f,exterior] using he

def outsideRoad (w : Wiring (k+1) n) (t : Twists (k+1) n) :=
  (wires w).change (turn (lift t))

lemma exterior_turn (w : Wiring (k+1) n) (t : Twists (k+1) n) (m : Wire k n → ℕ)
    (i : Node (k+1) n) :
    exterior (outsideRoad w t) m i = pins w m i ∘ flip (lift t i) := by
  rw [← exterior_eq]
  funext r
  have he := (wires w).deg_change (turn (lift t)) m (turn (lift t) (i,r))
  rw [turn_twice] at he
  exact he

lemma upper_one (b : Bool) (v : Name n) (j : Fin (k+2)) :
    upper (fun _ => 1) b v j = 1 := by
  cases j using Fin.cases with
  | zero => rw [upper_first]
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last,upper_last]
    | cast j => rw [upper_internal]

theorem ports (w : Wiring (k+1) n) (t : Twists (k+1) n) : Ports (outsideRoad w t) hub := by
  refine ⟨wires_separate w,?_,?_,?_⟩
  · intro m i
    rw [exterior_turn]
    have h₁ : flip (lift t i) 1 = 1 := by cases lift t i <;> rfl
    have h₄ : flip (lift t i) 4 = 4 := by cases lift t i <;> rfl
    rw [Function.comp_apply,Function.comp_apply,h₁,h₄]
    unfold pins
    split <;> exact ⟨rfl,rfl⟩
  · intro i hi r
    simp [hub] at hi
    rw [exterior_turn,Function.comp_apply,pins,ite_eq_left hi]
    generalize flip (lift t i) r = j
    fin_cases j <;> simp [hubPins,upper_one]
  · intro i
    exact ⟨(!i.1,i.2.1,1),rfl,fun he => (Bool.not_eq_self _).mp (congrArg Prod.fst he)⟩

end TspWeighted
