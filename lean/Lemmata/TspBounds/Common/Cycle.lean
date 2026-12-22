module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.TspBounds

/-! A cyclic order described by a permutation. Integrating an even
binary increment around it gives a consistent initial phase. -/
noncomputable section
namespace TspCount
open Finset
variable {I : Type} {n : ℕ}

def Single (p : Equiv.Perm I) : Prop :=
  ∀ f : I → Prop, (∀ i, f (p i) ↔ f i) → ∀ i j, f i ↔ f j

lemma single_fin (n : ℕ) : Single (finRotate n) := by
  intro f h i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have step (k : ℕ) (hk : k < n+1) : f ⟨k,hk⟩ ↔ f 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hl : k < n := by omega
        exact (by rw [← finRotate_of_lt hl]; exact (h _).trans (ih (by omega)))
    exact (step i i.isLt).trans (step j j.isLt).symm

def cycle (e : I ≃ Fin n) : Equiv.Perm I := (e.trans (finRotate n)).trans e.symm
lemma cycle_val (e : I ≃ Fin n) (i : I) : e (cycle e i) = finRotate n (e i) :=
  e.apply_symm_apply _

lemma single_cycle (e : I ≃ Fin n) : Single (cycle e) := by
  intro f h i j
  have he := single_fin n (f ∘ e.symm) (by
    intro k
    simpa [cycle] using h (e.symm k)) (e i) (e j)
  simpa using he

lemma cycle_ne (e : I ≃ Fin n) (hn : 2 ≤ n) (i : I) : cycle e i ≠ i := by
  intro h
  have ha := cycle_val e i
  rw [h] at ha
  cases n with
  | zero => omega
  | succ n =>
    have hv := congrArg Fin.val ha
    rw [coe_finRotate] at hv
    split at hv
    next he => rw [he,Fin.val_last] at hv; omega
    · omega

def partialCount (f : Fin n → Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, if h : i < n then (f ⟨i,h⟩).toNat else 0

lemma partial_full (f : Fin n → Bool) :
    partialCount f n = ∑ i, (f i).toNat := by
  rw [partialCount]
  exact (Finset.sum_fin_eq_sum_range (fun i : Fin n => (f i).toNat)).symm

lemma integrate_fin (f : Fin n → Bool) (h : (∑ i, (f i).toNat) % 2 = 0) :
    ∃ b : Fin n → Bool, ∀ i, b (finRotate n i) = (b i ^^ f i) := by
  cases n with
  | zero => exact ⟨f,fun i => Fin.elim0 i⟩
  | succ n =>
    let b (i : Fin (n+1)) := decide (partialCount f i.val % 2 = 1)
    refine ⟨b,?_⟩
    intro i
    have hu : partialCount f (i.val+1) = partialCount f i.val + (f i).toNat := by
      rw [partialCount,partialCount,sum_range_succ,dite_eq_left i.isLt]
    have hv : b (finRotate (n+1) i) = decide (partialCount f (i.val+1) % 2 = 1) := by
      unfold b
      rw [coe_finRotate]
      split
      next he => rw [he,Fin.val_last,partial_full]; simp [partialCount,h]
      · rfl
    rw [hv,hu]
    unfold b
    have turn (c : ℕ) (z : Bool) :
        decide ((c+z.toNat)%2=1) = (decide (c%2=1) ^^ z) := by
      rw [Nat.add_mod]
      rcases (show c%2=0 ∨ c%2=1 by omega) with hz|hz <;> rw [hz] <;> cases z <;> decide
    exact turn _ _

theorem integrate (e : I ≃ Fin n) [Fintype I] (f : I → Bool)
    (h : (∑ i, (f i).toNat) % 2 = 0) :
    ∃ b : I → Bool, ∀ i, b (cycle e i) = (b i ^^ f i) := by
  have hh : (∑ j, (f (e.symm j)).toNat) = ∑ i, (f i).toNat :=
    Equiv.sum_comp e.symm (fun i => (f i).toNat)
  obtain ⟨b,hb⟩ := integrate_fin (f ∘ e.symm) (by simpa only [Function.comp_apply,hh] using h)
  exact ⟨b ∘ e,fun i => by simp only [Function.comp_apply,cycle_val,hb,Equiv.symm_apply_apply]⟩

end TspCount
