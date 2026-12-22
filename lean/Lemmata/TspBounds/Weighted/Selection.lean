module

public import Lemmata.TspBounds.Weighted.Pins

@[expose] public section

namespace Lemmata.TspBounds

/-! The clean choice uses the active links and the unique triangle
edge between two active row ports. Both copies use the same seed. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k l n : ℕ}

def L (y : Seed l n) (i : Node l n) : Bool :=
  if hub i then y (.inl (root i.2.1 false))
  else !y (.inl (root i.2.1 (decide (i.2.2 = 2))))

def R (y : Seed l n) (i : Node l n) : Bool :=
  if hub i then y (.inl (root i.2.1 true))
  else y (.inr (i.2.1,decide (i.2.2 = 2)))

lemma lr (y : Seed l n) (i : Node l n) : lift (twist y) i = (L y i ^^ R y i) := by
  obtain ⟨b,p,j⟩ := i
  fin_cases j
  · exact twist_hub y p
  · exact twist_leaf y p false
  · exact twist_leaf y p true

def chosen (w : Wiring (k+1) n) (y : Seed (k+1) n) : Wire k n → ℕ
  | .inl (_,v,j) => (y (.inl (v,j.castSucc.succ))).toNat
  | .inr (.inl (v,a)) => (y (.inl (v,if a then Fin.last (k+1) else 0))).toNat
  | .inr (.inr (.inl (_,p,a))) => (!y (.inl (root p a))).toNat
  | .inr (.inr (.inr (_,r,c))) =>
      (rowBits w y (r,c) && rowBits w y (r,c+1)).toNat

lemma chosen_upper (w : Wiring (k+1) n) (y : Seed (k+1) n) (b v j) :
    upper (chosen w y) b v j = (y (.inl (v,j))).toNat := by
  cases j using Fin.cases with
  | zero => rw [upper_first]; rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last,upper_last]; rfl
    | cast j => rw [upper_internal]; rfl

lemma triangle_rule : ∀ x : Color → Bool, (x 0 ^^ x 1 ^^ x 2) = false →
    ∀ c, (x c && x (c+1)).toNat + (x (c-1) && x (c-1+1)).toNat = (x c).toNat :=
  by decide +kernel

variable {w : Wiring (k+1) n}

lemma chosen_total (y : Clean w) (b) (p : Port (Row (k+1) n)) :
    total (chosen w y.val) b p = (rowBits w y.val p).toNat :=
  triangle_rule (fun c => rowBits w y.val (p.1,c)) (y.property p.1) p.2

lemma chosen_slot (y : Clean w) (b) (s : Slot (k+1) n) :
    atSlot w (chosen w y.val) b s = (activity y.val s).toNat := by
  rw [atSlot,chosen_total,show rowBits w y.val (slots w s) = activity y.val s from
    at_site w y.val s]

def profile (x y : Bool) : Six :=
  ![x.toNat,0,(!x).toNat,(!y).toNat,0,y.toNat]

lemma chosen_hub (y : Clean w) (b p) :
    pins w (chosen w y.val) (b,p,0) = profile (L y.val (b,p,0)) (R y.val (b,p,0)) := by
  simp only [pins,ite_true,hubPins,chosen_upper]
  rfl

lemma chosen_leaf (y : Clean w) (b p a) :
    pins w (chosen w y.val) (b,p,leaf a) =
      profile (L y.val (b,p,leaf a)) (R y.val (b,p,leaf a)) := by
  rw [pins_leaf]
  simp only [leafPins,chosen_slot]
  cases a <;> simp [profile,L,R,leaf,hub,activity,control,branch,chosen]

theorem chosen_pins (y : Clean w) (i : Node (k+1) n) :
    pins w (chosen w y.val) i = profile (L y.val i) (R y.val i) := by
  obtain ⟨b,p,j⟩ := i
  fin_cases j
  · exact chosen_hub y b p
  · exact chosen_leaf y b p false
  · exact chosen_leaf y b p true

end TspWeighted
