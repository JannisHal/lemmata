module

public import Lemmata.TspBounds.Intervals.Room

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Flipping an interval toggles its incident flags, and affects at most
two links. Earlier breaks have larger secondary cost, so a change that
removes the incoming break must raise the primary cost strictly. -/

namespace Intervals
open Finset
open FixedHost.Rank.Paired.Layered

def flipAt {l : ℕ} (i j : ℕ) (b : Bits l) : Bits l :=
  fun k => if i ≤ k.val ∧ k.val < j then !(b k) else b k

def breaks {l : ℕ} (b : Bits l) : Bits l := fun k => b k ^^ b (prior k)
def count {l : ℕ} (b : Bits l) := ∑ k, (b k).toNat
def early {l : ℕ} (b : Bits l) := ∑ k, (l-k.val)*(b k).toNat
def paired {l : ℕ} (x : Pairs l) := ∑ k, hits (x k)
def flipPair (x : Pair) : Pair := (!x.1, !x.2)

variable {l : ℕ} {i j : ℕ}

lemma isolated (i : ℕ) (f : Fin l → ℕ) :
    (∑ k : Fin l, if k.val = i then f k else 0) =
      if h : i < l then f ⟨i,h⟩ else 0 := by
  split
  next h =>
    rw [sum_eq_single (⟨i,h⟩ : Fin l)]
    · simp
    · exact fun k _ hn => ite_eq_right (fun he => hn (Fin.ext he))
    · simp
  next h =>
    exact sum_eq_zero fun k _ => ite_eq_right (by omega)

lemma endpoints (w : Bits l) (hij : i < j) (k : Fin l) :
    (breaks (flipAt i j w) k).toNat +
      2 * (if k.val = i then (breaks w k).toNat else 0) +
      2 * (if k.val = j then (breaks w k).toNat else 0) ≤
    (breaks w k).toNat + (if k.val = i then 1 else 0) +
      (if k.val = j then 1 else 0) := by
  have hp : (prior k).val = k.val - 1 := rfl
  by_cases hk : k.val = 0
  · have hh := (prior_eq k).mpr hk
    simp [breaks, hh]
  simp only [breaks, flipAt]
  cases w k <;> cases w (prior k) <;> split_ifs <;> simp <;> omega

theorem two_links (w : Bits l) (hij : i < j) :
    count (breaks (flipAt i j w)) + 2*mark (breaks w) i + 2*mark (breaks w) j ≤
      count (breaks w) + 2 := by
  have hh := sum_le_sum (s := univ) (fun k _ => endpoints w hij k)
  simp only [sum_add_distrib, ← mul_sum, isolated] at hh
  unfold count mark
  split_ifs at * <;> omega

lemma earlier (w : Bits l) (hij : i < j) (hb : mark (breaks w) i = 1) (k : Fin l) :
    (l-k.val)*(breaks (flipAt i j w) k).toNat + (if k.val = i then l-i else 0) ≤
    (l-k.val)*(breaks w k).toNat + (if k.val = j then l-j else 0) := by
  have hh := endpoints w hij k
  by_cases h : k.val = i
  · subst i
    have hu : (breaks w k).toNat = 1 := by simpa [mark] using hb
    simp [hu, hij.ne] at hh ⊢
    exact Or.inr hh
  · by_cases hg : k.val = j
    · subst j
      simp only [h, ite_false, ite_true, add_zero]
      have h1 : (breaks (flipAt i k.val w) k).toNat ≤ 1 := by cases breaks _ _ <;> decide
      have := Nat.mul_le_mul_left (l-k.val) h1
      omega
    · simp only [h, hg, ite_false, mul_zero, add_zero] at hh ⊢
      exact Nat.mul_le_mul_left _ hh

theorem earlier_gain (w : Bits l) (hij : i < j) (hj : j ≤ l)
    (hb : mark (breaks w) i = 1) :
    early (breaks (flipAt i j w)) < early (breaks w) := by
  have hh := sum_le_sum (s := univ) (fun k _ => earlier w hij hb k)
  simp only [sum_add_distrib, isolated] at hh
  unfold early
  split_ifs at * <;> omega

lemma width (i j l : ℕ) :
    (∑ k : Fin l, if i ≤ k.val ∧ k.val < j then 1 else 0 : ℕ) ≤ j-i := by
  rw [← card_filter, ← Nat.card_Ico]
  exact card_le_card_of_injOn Fin.val
    (fun k h => mem_Ico.mpr (mem_filter.mp h).2) (fun _ _ _ _ h => Fin.ext h)

lemma flags_flip (x x' : Pairs l)
    (h : ∀ k, x' k = if i ≤ k.val ∧ k.val < j then flipPair (x k) else x k) :
    paired x' + 2*flagsIn x i j ≤ paired x + 2*(j-i) := by
  have hh (k : Fin l) :
      hits (x' k) + 2 * (if i ≤ k.val ∧ k.val < j then hits (x k) else 0) =
        hits (x k) + 2 * (if i ≤ k.val ∧ k.val < j then 1 else 0) := by
    rw [h k]
    split
    · cases h1 : (x k).1 <;> cases h2 : (x k).2 <;> simp [hits,flipPair,h1,h2]
    · simp
  have hw := sum_congr (s₁ := univ) rfl (fun k _ => hh k)
  simp only [sum_add_distrib, ← mul_sum] at hw
  unfold paired flagsIn
  have := width i j l
  omega

end Intervals
