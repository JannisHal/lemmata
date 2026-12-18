module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Degree
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Two layers per switch position. Colors zero and two start at the
first layer. Color one starts one layer later and wraps around.
Wires of colors zero and one then form a path through the nonzero
layers, which will carry a running parity.
-/

namespace Layered

abbrev Layer (l : ℕ) := Bool × Fin l
abbrev Slice (H : Type) (l : ℕ) := Layer l × H
abbrev Row (H : Type) (l n : ℕ) := Slice H l × Fin n
abbrev Half (H : Type) (l n : ℕ) := (Fin l × H) × Fin n
abbrev Fibre (H : Type) (n : ℕ) := H × Fin n
abbrev Var (H : Type) (n : ℕ) := Color × Fibre H n
abbrev Tile (H : Type) (l n : ℕ) := Var H n × Fin l
abbrev Draws (H : Type) (l n : ℕ) := Color × Slice H l → Equiv.Perm (Fin n)

variable {H : Type} {l n : ℕ}

def split : (Bool × Half H l n) ≃ Row H l n where
  toFun j := (((j.1,j.2.1.1),j.2.1.2),j.2.2)
  invFun j := (j.1.1.1,(j.1.1.2,j.1.2),j.2)
  left_inv _ := rfl
  right_inv _ := rfl

def shift (l : ℕ) : Equiv.Perm (Layer l) where
  toFun t := if t.1 then (false,finRotate l t.2) else (true,t.2)
  invFun t := if t.1 then (false,t.2) else (true,(finRotate l).symm t.2)
  left_inv := by
    rintro ⟨b,i⟩
    cases b
    · rfl
    · exact Prod.ext rfl ((finRotate l).symm_apply_apply i)
  right_inv := by
    rintro ⟨b,i⟩
    cases b
    · exact Prod.ext rfl ((finRotate l).apply_symm_apply i)
    · rfl

def slot (l : ℕ) (c : Color) : Equiv.Perm (Layer l) :=
  if c = 1 then shift l else Equiv.refl _

def offset (c : Color) := decide (c = 1)

@[simp] lemma slot_even (c : Color) (i : Fin l) :
    (slot l c (offset c,i)).1 = false := by
  by_cases h : c = 1 <;> simp [offset,slot,h,shift]

@[simp] lemma slot_odd (c : Color) (i : Fin l) :
    (slot l c (!offset c,i)).1 = true := by
  by_cases h : c = 1 <;> simp [offset,slot,h,shift]

def prior (i : Fin l) : Fin l := ⟨i.val - 1,by omega⟩

@[simp] lemma prior_eq (i : Fin l) : prior i = i ↔ i.val = 0 := by
  rw [Fin.ext_iff]
  simp only [prior]
  omega

lemma up (i : Fin l) (h : prior i ≠ i) : (prior i).val+1 = i.val := by
  simp only [prior_eq,ne_eq] at h
  simp only [prior]
  omega

lemma rotate_prior (i : Fin l) (h : prior i ≠ i) : finRotate l (prior i) = i := by
  have he := up i h
  cases l with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hk : (prior i).val < k := by omega
    exact (finRotate_of_lt hk).trans (Fin.ext he)

def order (H : Type) (l n : ℕ) : Order (Tile H l n) where
  prev i := (i.1,prior i.2)
  depth i := i.2.val
  earlier := by
    rintro ⟨v,i⟩ h
    have hh := up i (fun he => h (Prod.ext rfl he))
    exact Nat.lt_of_succ_le hh.le
  unique := by
    rintro ⟨v,i⟩ ⟨w,j⟩ hi hj he
    have h1 := up i (fun h => hi (Prod.ext rfl h))
    have h2 := up j (fun h => hj (Prod.ext rfl h))
    have he' := congrArg Prod.fst he
    exact Prod.ext he' (Fin.ext (h1.symm.trans
      ((congrArg (fun z : Tile H l n => z.2.val+1) he).trans h2)))

lemma heads [DecidableEq H] [Fintype H] :
    (order H l n).heads.card ≤ 3 * (Fintype.card H*n) := by
  let M := (order H l n).heads
  have hi : Set.InjOn (fun a : Tile H l n => a.1) (↑M : Set (Tile H l n)) := by
    rintro ⟨v,i⟩ hi ⟨w,j⟩ hj he
    have h1 : i.val = 0 := (prior_eq i).mp (congrArg Prod.snd
      ((Order.mem_heads _ _).mp hi))
    have h2 : j.val = 0 := (prior_eq j).mp (congrArg Prod.snd
      ((Order.mem_heads _ _).mp hj))
    exact Prod.ext he (Fin.ext (h1.trans h2.symm))
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (by simp [Var,Color,Fibre])

end Layered

end FixedHost.Rank.Paired
