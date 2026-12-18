module

public import Lemmata.PerfectComm.Deterministic.Sampler
public import Lemmata.PerfectComm.Iterated.Dominate

@[expose] public section

/-! A single greedy algorithm suffices for both domination steps.
The distribution z certifying progress may differ from w. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable {α : Type} {G : SimpleGraph α} {A V P : Finset α}
  {w z : α → ℝ} {τ : ℝ} {s k : ℕ}

theorem mixed_swap (G : SimpleGraph α) (w z : α → ℝ) (A P : Finset α) :
    ∑ x ∈ A, w x * deg G z P x = ∑ y ∈ P, z y * deg G w A y := by
  simp only [deg,Weighted.mass,nbr,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [@SimpleGraph.adj_comm _ G x y]
  split <;> simp [mul_comm]

theorem exp_bound (k : ℕ) : Real.exp (-(k:ℝ)) ≤ 1 / 2^k := by
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [Real.exp_nat_mul,mul_one] using
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he k).trans_eq (Real.exp_nat_mul 1 k).symm

theorem shrink_pow (lt : τ ≤ 1) (enough : (k:ℝ) ≤ s * τ) :
    (1-τ)^s ≤ (1:ℝ) / 2^k := by
  apply le_trans _ (exp_bound k)
  apply (pow_le_pow_left₀ (by linarith : 0 ≤ 1-τ) (b:=Real.exp (-τ))
    (by linarith [Real.add_one_le_exp (-τ)]) s).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith

namespace Dom
variable [Labels α]

def greedy (G : SimpleGraph α) (w : α → ℝ) (A P : Finset α) : ℕ → Finset α
  | 0 => ∅
  | i+1 =>
    let S := greedy G w A P i
    let L := A \ shadow G A S
    if e : P.Nonempty then
      insert (minimize P (fun y => -deg G w L y) (least P e)) S
    else S

theorem size (G : SimpleGraph α) (w : α → ℝ) (A P : Finset α) (s : ℕ) :
    greedy G w A P s ⊆ P ∧ (greedy G w A P s).card ≤ s := by
  induction s with
  | zero => simp [greedy]
  | succ i ih =>
    rw [greedy]
    split
    next e =>
      exact ⟨insert_subset (minimize_spec _ _ e).1 ih.1,
        (card_insert_le ..).trans (Nat.add_le_add_right ih.2 _)⟩
    next => exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩

omit [Labels α] in
theorem hit (nn : NN w) (nz : NN z) (pos : 0 ≤ τ)
    (hi : ∀ x ∈ A, τ * Weighted.mass z P < deg G z P x) {v : α}
    (best : ∀ y ∈ P, deg G w A y ≤ deg G w A v) :
    Weighted.mass w A * τ ≤ deg G w A v := by
  by_cases ne : A.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have low := hi x hx
    have p : 0 < Weighted.mass z P :=
      (mul_nonneg pos (nz.pos P)).trans_lt (low.trans_le (nz.dle G P x))
    have lhs := nn.sum_lower (U:=A) (fun u hu => (hi u hu).le)
    rw [mixed_swap] at lhs
    have both := lhs.trans (nz.sum_upper best)
    rw [← mul_assoc,mul_comm (Weighted.mass z P)] at both
    exact le_of_mul_le_mul_right both p
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [deg,Weighted.mass,nbr]

theorem mass_left (nn : NN w) (nz : NN z) (pos : 0 ≤ τ) (lt : τ ≤ 1)
    (hi : ∀ x ∈ A, τ * Weighted.mass z P < deg G z P x) (s : ℕ) :
    Weighted.mass w (A \ shadow G A (greedy G w A P s)) ≤ Weighted.mass w A * (1-τ)^s := by
  induction s with
  | zero => simp [greedy,shadow]
  | succ i ih =>
    rw [greedy,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr lt))
    let S := greedy G w A P i
    let L := A \ shadow G A S
    split
    next e =>
      let v := minimize P (fun y => -deg G w L y) (least P e)
      have best (y) (hy : y ∈ P) : deg G w L y ≤ deg G w L v :=
        neg_le_neg_iff.mp ((minimize_spec (fun t => -deg G w L t) (least P e) e).2 y hy)
      have eq : A \ shadow G A (insert v S) = L \ nbr G L v := by
        ext u
        simp [L,shadow,nbr]
        tauto
      rw [eq]
      have h := hit nn nz pos (fun x hx => hi x (mem_sdiff.mp hx).1) best
      have total : Weighted.mass w (L \ nbr G L v) + deg G w L v = Weighted.mass w L := sum_sdiff (nbr_sub ..)
      change Weighted.mass w (L \ nbr G L v) ≤ Weighted.mass w L * (1-τ)
      linarith only [h,total]
    next e =>
      have empty : A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h := hi x hx
        rw [not_nonempty_iff_eq_empty.mp e] at h
        simp [deg,Weighted.mass,nbr] at h
      simp [empty,Weighted.mass]

theorem cover (nn : NN w) (nz : NN z) (pos : 0 ≤ τ) (lt : τ ≤ 1)
    (hi : ∀ x ∈ A, τ * Weighted.mass z P < deg G z P x)
    (enough : (k:ℝ) ≤ s * τ) :
    Weighted.mass w (A \ shadow G A (greedy G w A P s)) ≤ Weighted.mass w A / 2^k :=
  (mass_left nn nz pos lt hi s).trans
    ((mul_le_mul_of_nonneg_left (shrink_pow lt enough) (nn.pos A)).trans_eq (by ring))

/-- The domination for the high-degree menu uses at most m² names. -/
def centers (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) (m : ℕ) :=
  greedy G w (hot G w V q) V (m^2)

theorem centers_ok {m : ℕ} {q : ℝ} (G : SimpleGraph α) (nn : NN w)
    (pq : 0 < q) (pr : 0 < m) (cap : Weighted.mass w V ≤ m*q) :
    centers G w V q m ⊆ V ∧ (centers G w V q m).card ≤ m^2 ∧
      Weighted.mass w (hot G w V q \ shadow G V (centers G w V q m)) ≤ q := by
  have pm : (1:ℝ) ≤ m := by exact_mod_cast pr
  let A := hot G w V q
  let S := centers G w V q m
  have lo : (1 / (m:ℝ)) * Weighted.mass w V ≤ q := by
    exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 1 / (m:ℝ))).trans_eq
      (by field_simp)
  have hi (x) (hx : x ∈ A) := lo.trans_lt (mem_filter.mp hx).2
  have enough : (m:ℝ) ≤ ((m^2:ℕ):ℝ) * (1/m) := by
    push_cast
    exact le_of_eq (by field_simp)
  have left := cover nn nn (by positivity) (one_div_le_one_div_of_le (by norm_num) pm |>.trans
    (by norm_num : (1:ℝ)/1 ≤ 1)) hi enough
  have mv := (nn.mono (hot_sub G w V q)).trans cap
  have small : Weighted.mass w A / 2^m ≤ q := by
    rw [div_le_iff₀ (by positivity),mul_comm q]
    exact mv.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le) pq.le)
  exact ⟨(size ..).1,(size ..).2,(nn.mono
    (sdiff_subset_sdiff le_rfl (shadow_mono G (hot_sub ..) (le_refl S)))).trans (left.trans small)⟩

end Dom
end Lemmata.PerfectComm.StabGen
