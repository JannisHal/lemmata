module

public import Lemmata.RelativeNash.Multi

@[expose] public section

/-!
# Reductions between relative and additive approximation (Corollaries 3.2, 3.3)

The auxiliary game of Section 3 replaces the action of each opponent `j`, with
probability `t`, by a draw from the reserve `b j`. Its table `aux A t b` is an
explicit finite expression in the original table. We prove that its deviation
payoffs against `p` are exactly the deviation payoffs of the original game
against `(1-t) p + t b`, and derive both reductions of Corollary 3.2 as well
as the payoff map used for Corollary 3.3.

The complexity-theoretic parts of the corollaries (PPAD membership and hardness,
running times, the exponential-time hypothesis) are not formalized: the library
proves the mathematical statements that the search reductions rely on.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.Multi
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Summing over pure profiles with a prescribed action of player `i` factorizes. -/
lemma sum_slice (i : ι) (a : α i) (g : ∀ j, α j → ℝ) :
    ∑ s : Pure α, (if s i = a then (1 : ℝ) else 0) * ∏ j ∈ univ.erase i, g j (s j) =
      ∏ j ∈ univ.erase i, ∑ c, g j c := by
  let g' : ∀ j, α j → ℝ := Function.update g i (fun c => if c = a then 1 else 0)
  have hprod := Fintype.prod_sum (fun j c => g' j c)
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)] at hprod
  have hi : ∑ c, g' i c = 1 := by simp [g']
  rw [hi, one_mul] at hprod
  have hrest : ∏ j ∈ univ.erase i, ∑ c, g' j c = ∏ j ∈ univ.erase i, ∑ c, g j c :=
    prod_congr rfl fun j hj => by simp [g', Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hrest] at hprod
  rw [hprod]
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp [g']
  · exact prod_congr rfl fun j hj => by simp [g', Function.update_of_ne (ne_of_mem_erase hj)]

/-- The point-mass profile of a pure profile. -/
def pts (s : Pure α) : Mixed α := fun j c => if c = s j then 1 else 0

/-- The auxiliary game of Lemma 3.1 and Corollary 3.2. -/
def aux (A : ι → Pure α → ℝ) (t : ℝ) (b : Mixed α) : ι → Pure α → ℝ :=
  fun i s => dev A (mixP t (pts s) b) i (s i)

lemma mixP_pts_apply (t : ℝ) (s : Pure α) (b : Mixed α) (j : ι) (c : α j) :
    mixP t (pts s) b j c =
      (1 - t) * (if c = s j then 1 else 0) + t * b j c := by
  simp [mixP, mix, pts]

/-- The auxiliary payoffs against `p` are the original payoffs against `(1-t) p + t b`. -/
theorem dev_aux (A : ι → Pure α → ℝ) (t : ℝ) (b : Mixed α) {p : Mixed α} (hp : Dist p)
    (i : ι) (a : α i) : dev (aux A t b) p i a = dev A (mixP t p b) i a := by
  unfold dev devPay others
  -- Replace the auxiliary payoff on the slice `s i = a`.
  have h1 : ∀ s : Pure α, (if s i = a then (1 : ℝ) else 0) * (∏ j ∈ univ.erase i, p j (s j)) *
      aux A t b i s =
      ∑ r : Pure α, (if r i = a then (1 : ℝ) else 0) * A i r *
        ((if s i = a then (1 : ℝ) else 0) *
          ∏ j ∈ univ.erase i, (p j (s j) * mixP t (pts s) b j (r j))) := by
    intro s
    by_cases hs : s i = a
    · simp only [hs, ite_true, one_mul, aux, dev, devPay, others, Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [prod_mul_distrib]
      ring
    · simp [hs]
  simp only [h1]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]
  have h2 := sum_slice i a (fun j c => p j c * mixP t (pts (Function.update r j c)) b j (r j))
  -- Rewrite the summand so that its `j`-th factor depends only on `s j`.
  have h3 : ∀ s : Pure α, (if s i = a then (1 : ℝ) else 0) *
      ∏ j ∈ univ.erase i, (p j (s j) * mixP t (pts s) b j (r j)) =
      (if s i = a then (1 : ℝ) else 0) *
      ∏ j ∈ univ.erase i, (p j (s j) * mixP t (pts (Function.update r j (s j))) b j (r j)) := by
    intro s
    congr 1
    refine prod_congr rfl fun j _ => ?_
    simp [mixP_pts_apply]
  simp only [h3]
  rw [h2]
  have h4 : ∀ j, ∑ c, p j c * mixP t (pts (Function.update r j c)) b j (r j) =
      mixP t p b j (r j) := by
    intro j
    simp only [mixP_pts_apply, Function.update_self]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hp j).2]
    simp [mixP, mix, mul_comm]
  simp only [h4]
  ring

lemma pay_aux (A : ι → Pure α → ℝ) (t : ℝ) (b : Mixed α) {p : Mixed α} (hp : Dist p)
    (i : ι) : pay (aux A t b) p i = avg (p i) (dev A (mixP t p b) i) := by
  rw [pay_eq_avg]
  unfold avg
  exact sum_congr rfl fun a _ => by rw [dev_aux A t b hp]

/-! ## The two reductions of Corollary 3.2 -/

/-- First reduction: with payoffs in `[0,1]` a relative solution is an additive one. -/
theorem additive_of_relative {A : ι → Pure α → ℝ} (hA0 : ∀ i s, 0 ≤ A i s)
    (hA1 : ∀ i s, A i s ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {x : Mixed α} (h : RelANE ε A x) :
    AddANE ε A x := by
  refine ⟨h.1, fun i a => ?_⟩
  have := h.2 i a
  have h0 := dev_nonneg hA0 h.1 i a
  have h1 := dev_le_one hA1 h.1 i a
  nlinarith

/-- Each payoff function is either zero or attains one at its anchor `a i`.
This is the normalization of Section 3. -/
def Normalized (A : ι → Pure α → ℝ) (a : ι → Pure α) : Prop :=
  ∀ i, (∀ s, A i s = 0) ∨ 1 ≤ A i (a i)

lemma dev_zero {A : ι → Pure α → ℝ} {i : ι} (h : ∀ s, A i s = 0) (x : Mixed α) (c : α i) :
    dev A x i c = 0 := by
  simp [dev, devPay, h]

/-- **Second reduction of Corollary 3.2.** Let `t = ε/2`, `v = (t/(k-1))^(k-1)` and
reserve with the distributions of (3.3). Any additive `t v` equilibrium `p` of the
explicit auxiliary game decodes to the relative `ε` equilibrium `(1-t) p + t b`. -/
theorem relative_of_additive_aux {A : ι → Pure α → ℝ} (hA : ∀ i s, 0 ≤ A i s)
    (a : ι → Pure α) (hnorm : Normalized A a) (hk : 2 ≤ Fintype.card ι)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 2 * t ≤ 1) {p : Mixed α}
    (h : AddANE (t * (t / ((Fintype.card ι : ℝ) - 1)) ^ (Fintype.card ι - 1))
      (aux A t (anchorRes a)) p) :
    RelANE (2 * t) A (mixP t p (anchorRes a)) := by
  set v := (t / ((Fintype.card ι : ℝ) - 1)) ^ (Fintype.card ι - 1) with hv
  have ht1 : t ≤ 1 := by linarith
  have hb := anchorRes_dist a hk
  have hx := dist_mixP ht ht1 h.1 hb
  set x := mixP t p (anchorRes a)
  refine ⟨hx, fun i c => ?_⟩
  rcases hnorm i with hz | hone
  · rw [dev_zero hz, mul_zero]
    rw [pay_eq_avg]
    exact avg_nonneg (hx i) fun c => le_of_eq (dev_zero hz x c).symm
  -- A best deviation `m` and the floor `v ≤ V`.
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ (dev A x i) ⟨c, mem_univ c⟩
  have hres : ∀ j d, t * anchorRes a j d ≤ x j d := fun j d =>
    mix_lower ht1 (h.1 j) (anchorRes a j) d
  have hfloor := floor_of_reserve hA a hk ht hx hres i
  have hv0 : 0 ≤ v := by
    have : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
      linarith
    positivity
  have hV : v ≤ dev A x i m := by
    calc v ≤ v * A i (a i) := le_mul_of_one_le_right hv0 hone
      _ ≤ dev A x i (a i i) := hfloor
      _ ≤ dev A x i m := hm _ (mem_univ _)
  -- The additive guarantee in the auxiliary game.
  have hadd := h.2 i m
  rw [dev_aux A t _ h.1, pay_aux A t _ h.1] at hadd
  -- Expand the actual payoff.
  have hpay : pay A x i = (1 - t) * avg (p i) (dev A x i) + t * avg (anchorRes a i) (dev A x i) := by
    rw [pay_eq_avg]
    change avg ((1 - t) • p i + t • anchorRes a i) _ = _
    rw [avg_mix]
  have hb0 : 0 ≤ avg (anchorRes a i) (dev A x i) := avg_nonneg (hb i) (dev_nonneg hA hx i)
  have hc := hm c (mem_univ c)
  have hdc := dev_nonneg hA hx i c
  change dev A x i m ≤ avg (p i) (dev A x i) + t * v at hadd
  have hVm : 0 ≤ dev A x i m := hv0.trans hV
  have e1 : (1 - t) * (t * v) ≤ (1 - t) * (t * dev A x i m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV ht) (by linarith)
  have e2 : (1 - 2 * t) * dev A x i c ≤ (1 - 2 * t) * dev A x i m :=
    mul_le_mul_of_nonneg_left hc (by linarith)
  have e3 : 0 ≤ t ^ 2 * dev A x i m := mul_nonneg (sq_nonneg t) hVm
  rw [hpay]
  nlinarith [mul_nonneg ht hb0, mul_le_mul_of_nonneg_left hadd (show 0 ≤ 1 - t by linarith)]

/-! ## The payoff map of Corollary 3.3 -/

lemma dev_affine (A : ι → Pure α → ℝ) {x : Mixed α} (hx : Dist x) (i : ι) (a : α i) :
    dev (fun j s => (1 + A j s) / 2) x i a = (1 + dev A x i a) / 2 := by
  have h1 : dev (fun _ _ => (1 : ℝ)) x i a = 1 := by
    rw [dev_eq_pay]; exact pay_one_dist (dist_update hx i (point_mem' a)) i
  have : dev (fun j s => (1 + A j s) / 2) x i a =
      (dev (fun _ _ => (1 : ℝ)) x i a + dev A x i a) / 2 := by
    unfold dev devPay
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine sum_congr rfl fun s _ => by ring
  rw [this, h1]

lemma pay_affine (A : ι → Pure α → ℝ) {x : Mixed α} (hx : Dist x) (i : ι) :
    pay (fun j s => (1 + A j s) / 2) x i = (1 + pay A x i) / 2 := by
  rw [pay_eq_avg, pay_eq_avg]
  unfold avg
  simp only [dev_affine A hx]
  rw [show ∑ a, x i a * ((1 + dev A x i a) / 2) = (∑ a, x i a + ∑ a, x i a * dev A x i a) / 2 by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact sum_congr rfl fun a _ => by ring]
  rw [(hx i).2]

/-- **The map in Corollary 3.3.** Replacing each payoff `z ∈ [0,1]` by `(1+z)/2`
gives payoffs in `[1/2,1]`, and a relative `ε` solution of the new game is an
additive `2ε` solution of the original game. -/
theorem additive_of_relative_half {A : ι → Pure α → ℝ} (hA0 : ∀ i s, 0 ≤ A i s)
    (hA1 : ∀ i s, A i s ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {x : Mixed α}
    (h : RelANE ε (fun j s => (1 + A j s) / 2) x) : AddANE (2 * ε) A x := by
  refine ⟨h.1, fun i a => ?_⟩
  have := h.2 i a
  rw [dev_affine A h.1, pay_affine A h.1] at this
  have h1 := dev_le_one hA1 h.1 i a
  have h0 := dev_nonneg hA0 h.1 i a
  nlinarith

end Lemmata.RelativeNash.Multi
