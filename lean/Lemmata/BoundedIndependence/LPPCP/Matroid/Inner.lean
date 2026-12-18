module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Symbol

/-! A short deterministic inner alphabet. Exhaustive search is over *one*
block: there are `(2^h)^64` candidate strings and `2^h` entries to fill.
Only the proof uses the real exponential kernel; the scan uses bit counts. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP.Bases.RS
variable {h n : ℕ} {F : Type}

lemma space (a : Fin n → Cube (64*h)) (hn : n ≤ 2^h) :
    ∃ b, ∀ i, 24*(h:ℝ) ≤ dist b (a i) := by
  let f (b : Cube (64*h)) := ∑ i, densityKernel (1/8) (a i) b
  obtain ⟨b,_,hb⟩ := exists_min_image univ f univ_nonempty
  have hf : f b ≤ (U (64*h)).avg f := by
    simpa using (U (64*h)).mono (f := fun _ => f b) (g := f) fun y => hb y (mem_univ y)
  have he : (U (64*h)).avg f = n := by unfold f; rw [Law.sum]; simp [kernel_mass]
  have hn' : (n:ℝ) ≤ exp (↑(64*h : ℕ)*(1/8)^2) := by
    apply le_trans (b := (2:ℝ)^h) (by exact_mod_cast hn)
    apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) _)
    rw [← exp_nat_mul]; push_cast; apply le_of_eq; congr 1; ring
  refine ⟨b,fun i => ?_⟩
  by_contra! h'
  have hu : densityKernel (1/8) (a i) b ≤ f b := single_le_sum
    (f := fun j => densityKernel (1/8) (a j) b)
    (fun _ _ => kernel_pos (by norm_num) (by norm_num) _ _) (mem_univ i)
  apply (hu.trans (hf.trans (he.le.trans hn'))).not_gt (kernel_large (by norm_num) (by norm_num) _ _ _)
  rw [dist_symm]; push_cast; linarith

def count (x y : Cube n) := (support (xor x y)).card

lemma count_eq (x y : Cube n) : (count x y : ℝ) = dist x y := by rw [dist_wt,wt_card]; rfl

def nextWord (a : Fin n → Cube (64*h)) :=
  (univ.toList.find? (fun b => decide (∀ i, 24*h ≤ count b (a i)))).getD (zeroWord _)

lemma fresh (a : Fin n → Cube (64*h)) (hn : n ≤ 2^h) (i : Fin n) :
    24*(h:ℝ) ≤ dist (nextWord a) (a i) := by
  let P := fun b => decide (∀ i, 24*h ≤ count b (a i))
  have hp : P (nextWord a) = true := by
    change P ((univ.toList.find? P).getD _) = true
    cases he : univ.toList.find? P with
    | some b => exact List.find?_some he
    | none =>
      obtain ⟨b,hb⟩ := space a hn
      exfalso; apply List.find?_eq_none.mp he b (by simp); apply decide_eq_true; intro j
      have := hb j; rw [← count_eq] at this; exact_mod_cast this
  rw [← count_eq]; exact_mod_cast (of_decide_eq_true hp i)

def table (h : ℕ) : (n : ℕ) → Fin n → Cube (64*h)
  | 0 => Fin.elim0
  | n+1 => let a := table h n; Fin.cons (nextWord a) a

lemma table_dist (hn : n ≤ 2^h) (i j : Fin n) (he : i ≠ j) :
    24*(h:ℝ) ≤ dist (table h n i) (table h n j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hn' : n ≤ 2^h := by omega
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (he rfl).elim
    · simpa [table] using fresh (table h n) hn' _
    · rw [dist_symm]; simpa [table] using fresh (table h n) hn' _
    · simpa [table] using ih hn' _ _ (fun h => he (congrArg Fin.succ h))

def inner (idx : F ≃ Fin (2^h)) (a : F) := table h (2^h) (idx a)

def Separated (u : F → Cube (64*h)) := ∀ a b, a ≠ b → 24*(h:ℝ) ≤ dist (u a) (u b)

theorem inner_dist (idx : F ≃ Fin (2^h)) : Separated (inner idx) :=
  fun _ _ he => table_dist le_rfl _ _ (idx.injective.ne he)

theorem candidates (h : ℕ) : (univ : Finset (Cube (64*h))).toList.length = (2^h)^64 := by
  simp [pow_mul,Nat.mul_comm 64 h]

variable [Fintype F] [Zero F] {u : F → Cube (64*h)}

def nearest (u : F → Cube (64*h)) (w : Cube (64*h)) :=
  (univ.toList.find? (fun a => decide (count w (u a) < 12*h))).getD 0

lemma nearest_correct (hu : Separated u) (w : Cube (64*h)) (a : F)
    (ha : dist w (u a) < 12*(h:ℝ)) : nearest u w = a := by
  let P := fun b => decide (count w (u b) < 12*h)
  change (univ.toList.find? P).getD 0 = a
  cases he : univ.toList.find? P with
  | none =>
    exfalso; apply List.find?_eq_none.mp he a (by simp); apply decide_eq_true
    rw [← count_eq] at ha; exact_mod_cast ha
  | some b =>
    have hb : count w (u b) < 12*h := by simpa [P] using List.find?_some he
    have hb' : (count w (u b) : ℝ) < 12*(h:ℝ) := by exact_mod_cast hb
    rw [count_eq,dist_symm] at hb'
    change b = a; by_contra hn
    linarith only [hu b a hn,ha,hb',dist_triangle (u b) w (u a)]

end LPPCP.Bases.RS
