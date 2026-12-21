module

public import Lemmata.RelativeNash.Core

@[expose] public section

/-!
# Games with finitely many players

Players form a finite type `ι` and player `i` has the finite action type `α i`.
A payoff function `A i` assigns player `i` a real payoff at each pure profile.
Mixed profiles are independent distributions, one per player.

The expected payoff of player `i` when every opponent `j` plays `x j` and player
`i` plays the vector `p` is `devPay A x i p`. It does not depend on `x i`.
The payoff of a pure deviation to `a` is `dev A x i a`, and the payoff at `x`
itself is `pay A x i`. The relative condition (1.1) of the paper is the finite
family of pure-deviation inequalities `(1-ε) * dev ≤ pay`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.Multi

open Lemmata.RelativeNash.FixedPoint
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Pure profiles. -/
abbrev Pure (α : ι → Type) := (i : ι) → α i

/-- Mixed profiles, as vectors of real weights. -/
abbrev Mixed (α : ι → Type) := (i : ι) → α i → ℝ

/-- Probability, under the opponents of `i`, of their part of a pure profile. -/
def others (x : Mixed α) (i : ι) (s : Pure α) : ℝ :=
  ∏ j ∈ univ.erase i, x j (s j)

/-- Expected payoff of player `i` playing `p` against the opponents in `x`. -/
def devPay (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) (p : α i → ℝ) : ℝ :=
  ∑ s, p (s i) * others x i s * A i s

/-- Payoff of the pure deviation of player `i` to `a`. -/
def dev (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) (a : α i) : ℝ :=
  devPay A x i (fun b => if b = a then 1 else 0)

/-- Expected payoff of player `i` at the profile `x`. -/
def pay (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) : ℝ :=
  ∑ s, (∏ j, x j (s j)) * A i s

lemma point_mem' {β : Type} [Fintype β] [DecidableEq β] (a : β) :
    (fun b => if b = a then (1 : ℝ) else 0) ∈ distSet β := by
  refine ⟨fun b => ?_, by simp⟩
  dsimp only; split <;> norm_num

/-- Every component is a distribution. -/
def Dist (x : Mixed α) : Prop := ∀ i, x i ∈ distSet (α i)

/-- Relative `ε`-approximate Nash equilibrium. -/
def RelANE (ε : ℝ) (A : ι → Pure α → ℝ) (x : Mixed α) : Prop :=
  Dist x ∧ ∀ i a, (1 - ε) * dev A x i a ≤ pay A x i

/-- Additive `δ`-approximate Nash equilibrium. -/
def AddANE (δ : ℝ) (A : ι → Pure α → ℝ) (x : Mixed α) : Prop :=
  Dist x ∧ ∀ i a, dev A x i a ≤ pay A x i + δ

lemma pay_eq_devPay (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) :
    pay A x i = devPay A x i (x i) := by
  unfold pay devPay others
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_prod_erase univ (fun j => x j (s j)) (mem_univ i)]

lemma devPay_eq_sum (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) (p : α i → ℝ) :
    devPay A x i p = ∑ a, p a * dev A x i a := by
  unfold dev devPay
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq univ (s i)]
  simp [mul_assoc]

lemma devPay_eq_avg (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) (p : α i → ℝ) :
    devPay A x i p = avg p (dev A x i) :=
  devPay_eq_sum A x i p

lemma pay_eq_avg (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) :
    pay A x i = avg (x i) (dev A x i) := by
  rw [pay_eq_devPay, devPay_eq_avg]

/-- Changing the strategy of player `i` does not change their deviation payoffs. -/
lemma others_update (x : Mixed α) (i : ι) (q : α i → ℝ) (s : Pure α) :
    others (Function.update x i q) i s = others x i s := by
  unfold others
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

lemma dev_update (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) (q : α i → ℝ) (a : α i) :
    dev A (Function.update x i q) i a = dev A x i a := by
  unfold dev devPay
  simp only [others_update]

lemma others_nonneg {x : Mixed α} (hx : Dist x) (i : ι) (s : Pure α) :
    0 ≤ others x i s :=
  prod_nonneg fun j _ => (hx j).1 (s j)

lemma indicator_nonneg {β : Type} [DecidableEq β] (a b : β) :
    0 ≤ (fun c : β => if c = a then (1 : ℝ) else 0) b := by
  dsimp only; split <;> norm_num

lemma dev_nonneg {A : ι → Pure α → ℝ} (hA : ∀ i s, 0 ≤ A i s) {x : Mixed α}
    (hx : Dist x) (i : ι) (a : α i) : 0 ≤ dev A x i a := by
  unfold dev devPay
  exact sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (indicator_nonneg _ _) (others_nonneg hx i s)) (hA i s)

lemma avg_nonneg {β : Type} [Fintype β] {p u : β → ℝ} (hp : p ∈ distSet β)
    (hu : ∀ a, 0 ≤ u a) : 0 ≤ avg p u :=
  sum_nonneg fun a _ => mul_nonneg (hp.1 a) (hu a)

lemma avg_le_max {β : Type} [Fintype β] {p u : β → ℝ} (hp : p ∈ distSet β)
    {c : ℝ} (hc : ∀ a, u a ≤ c) : avg p u ≤ c := by
  calc avg p u ≤ ∑ a, p a * c := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hc a) (hp.1 a)
    _ = c := by rw [← sum_mul, hp.2, one_mul]

/-- The expected value of a constant is the product of the total masses. -/
lemma pay_one (y : Mixed α) (i : ι) :
    pay (fun _ _ => (1 : ℝ)) y i = ∏ j, ∑ c, y j c := by
  unfold pay
  simp only [mul_one]
  exact (Fintype.prod_sum (fun j c => y j c)).symm

lemma pay_one_dist {y : Mixed α} (hy : Dist y) (i : ι) :
    pay (fun _ _ => (1 : ℝ)) y i = 1 := by
  rw [pay_one]
  exact prod_eq_one fun j _ => (hy j).2

lemma dist_update {x : Mixed α} (hx : Dist x) (i : ι) {q : α i → ℝ}
    (hq : q ∈ distSet (α i)) : Dist (Function.update x i q) := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hq
  · rw [Function.update_of_ne h]; exact hx j

/-- Deviation payoffs are payoffs of updated profiles. -/
lemma dev_eq_pay (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) (a : α i) :
    dev A x i a = pay A (Function.update x i (fun b => if b = a then 1 else 0)) i := by
  rw [pay_eq_devPay, Function.update_self]
  unfold dev devPay
  simp only [others_update]

/-- With payoffs at most one, every deviation payoff is at most one. -/
lemma dev_le_one {A : ι → Pure α → ℝ} (hA : ∀ i s, A i s ≤ 1) {x : Mixed α}
    (hx : Dist x) (i : ι) (a : α i) : dev A x i a ≤ 1 := by
  have key : dev A x i a ≤ dev (fun _ _ => (1 : ℝ)) x i a := by
    unfold dev devPay
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hA i s)
      (mul_nonneg (indicator_nonneg _ _) (others_nonneg hx i s))
  refine key.trans (le_of_eq ?_)
  rw [dev_eq_pay]
  exact pay_one_dist (dist_update hx i (point_mem' a)) i

/-! ## Existence by Kakutani's theorem -/

/-- The set of mixed profiles. -/
def profiles (α : ι → Type) [∀ i, Fintype (α i)] : Set (Mixed α) :=
  Set.pi Set.univ fun i => distSet (α i)

lemma mem_profiles {x : Mixed α} : x ∈ profiles α ↔ Dist x := by
  simp [profiles, Dist, Set.mem_pi]

lemma continuous_dev (A : ι → Pure α → ℝ) (i : ι) (a : α i) :
    Continuous fun x : Mixed α => dev A x i a := by
  unfold dev devPay others
  fun_prop

/-- Simultaneous best replies against any continuous transformation of the
profile. With the identity this is Nash's theorem. -/
theorem fixed_replies [∀ i, Nonempty (α i)] (A : ι → Pure α → ℝ)
    (F : Mixed α → Mixed α) (hF : Continuous F) :
    ∃ p : Mixed α, Dist p ∧ ∀ i, p i ∈ replies (dev A (F p) i) := by
  classical
  let S := profiles α
  have hc : Convex ℝ S := convex_pi fun i _ => convex_dist (α i)
  have hk : IsCompact S := isCompact_univ_pi fun i => compact_dist (α i)
  have hn : S.Nonempty := by
    refine ⟨fun i => fun b => if Classical.arbitrary (α i) = b then 1 else 0, ?_⟩
    intro i _
    exact point_mem _
  let f : S → Set (Mixed α) := fun z => Set.pi Set.univ fun i => replies (dev A (F z.1) i)
  have hg : closedGraph f := by
    have hset : {z : S × Mixed α | z.2 ∈ f z.1} =
        ⋂ i, {z : S × Mixed α | z.2 i ∈ replies (dev A (F z.1.1) i)} := by
      ext z; simp [f, Set.mem_pi]
    change IsClosed {z : S × Mixed α | z.2 ∈ f z.1}
    rw [hset]
    refine isClosed_iInter fun i => ?_
    apply closed_replies (X := S × Mixed α) (fun z => z.2 i) (fun z => dev A (F z.1.1) i)
    · exact (continuous_apply i).comp continuous_snd
    · exact continuous_pi fun a => (continuous_dev A i a).comp
        (hF.comp (continuous_subtype_val.comp continuous_fst))
  have hv : ∀ z, f z ⊆ S ∧ Convex ℝ (f z) ∧ (f z).Nonempty := by
    intro z
    refine ⟨fun q hq i _ => (hq i (Set.mem_univ i)).1,
      convex_pi fun i _ => convex_replies _, ?_⟩
    exact Set.univ_pi_nonempty_iff.mpr fun i => replies_nonempty _
  obtain ⟨z, hz⟩ := kakutani_fixed_point S hc hk hn f hg hv
  exact ⟨z.1, mem_profiles.mp z.2, fun i => hz i (Set.mem_univ i)⟩

/-- Nash's theorem for finitely many players. -/
theorem nash [∀ i, Nonempty (α i)] (A : ι → Pure α → ℝ) :
    ∃ x : Mixed α, RelANE 0 A x := by
  obtain ⟨x, hx, h⟩ := fixed_replies A id continuous_id
  refine ⟨x, hx, fun i a => ?_⟩
  rw [pay_eq_avg, sub_zero, one_mul]
  exact (h i).2 a

/-! ## Reservation (Lemma 3.1) -/

/-- The profile `(1-t) p + t b` of (3.1). -/
def mixP (t : ℝ) (p b : Mixed α) : Mixed α := fun i => mix t (p i) (b i)

lemma continuous_mixP (t : ℝ) (b : Mixed α) : Continuous fun p : Mixed α => mixP t p b := by
  unfold mixP mix
  fun_prop

lemma dist_mixP {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {p b : Mixed α} (hp : Dist p)
    (hb : Dist b) : Dist (mixP t p b) :=
  fun i => mix_dist ht ht' (hp i) (hb i)

/-- **Lemma 3.1.** For any reserved distributions `b` there are `p` such that every
action used by `p i` is a best response to `x = (1-t) p + t b`. In particular `x`
is a relative `t`-approximate equilibrium. -/
theorem reserve [∀ i, Nonempty (α i)] {A : ι → Pure α → ℝ} (hA : ∀ i s, 0 ≤ A i s)
    {b : Mixed α} (hb : Dist b) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ p : Mixed α, Dist p ∧ (∀ i, p i ∈ replies (dev A (mixP t p b) i)) ∧
      RelANE t A (mixP t p b) := by
  obtain ⟨p, hp, h⟩ := fixed_replies A (fun p => mixP t p b) (continuous_mixP t b)
  have hx := dist_mixP ht ht' hp hb
  refine ⟨p, hp, h, hx, fun i a => ?_⟩
  rw [pay_eq_avg]
  change (1 - t) * dev A (mixP t p b) i a ≤ avg ((1-t) • p i + t • b i) _
  rw [avg_mix]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ((h i).2 a) (sub_nonneg.mpr ht'))
    (mul_nonneg ht (avg_nonneg (hb i) (dev_nonneg hA hx i)))

/-! ## The payoff floor (3.3) -/

/-- A deviation payoff is at least the contribution of a single opponent profile. -/
lemma dev_floor {A : ι → Pure α → ℝ} (hA : ∀ i s, 0 ≤ A i s) {x : Mixed α} (hx : Dist x)
    (i : ι) (s₀ : Pure α) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ j, j ≠ i → c ≤ x j (s₀ j)) :
    c ^ (Fintype.card ι - 1) * A i s₀ ≤ dev A x i (s₀ i) := by
  unfold dev devPay
  have hterm : others x i s₀ * A i s₀ ≤
      ∑ s, (if s i = s₀ i then (1 : ℝ) else 0) * others x i s * A i s := by
    have := Finset.single_le_sum (f := fun s => (if s i = s₀ i then (1 : ℝ) else 0) *
      others x i s * A i s) (fun s _ => mul_nonneg (mul_nonneg (indicator_nonneg _ _)
      (others_nonneg hx i s)) (hA i s)) (mem_univ s₀)
    simpa using this
  refine le_trans ?_ hterm
  refine mul_le_mul_of_nonneg_right ?_ (hA i s₀)
  unfold others
  have hcard : Fintype.card ι - 1 = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
  rw [hcard, ← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hc0) (fun j hj => hc j (ne_of_mem_erase hj))

/-- The reserved distributions of (3.3): player `j` spreads its reserve evenly over its
components of maximizing outcomes `a i` of the other players. -/
def anchorRes (a : ι → Pure α) (j : ι) : α j → ℝ :=
  fun c => (1 / ((Fintype.card ι : ℝ) - 1)) * ∑ i ∈ univ.erase j, if a i j = c then 1 else 0

lemma anchorRes_dist (a : ι → Pure α) (hk : 2 ≤ Fintype.card ι) : Dist (anchorRes a) := by
  have hk' : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
    linarith
  intro j
  refine ⟨fun c => mul_nonneg (by positivity) (sum_nonneg fun i _ => indicator_nonneg _ _), ?_⟩
  unfold anchorRes
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true, sum_const, card_erase_of_mem (mem_univ j),
    card_univ, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

lemma anchorRes_ge (a : ι → Pure α) (hk : 2 ≤ Fintype.card ι) {i j : ι} (h : j ≠ i) :
    1 / ((Fintype.card ι : ℝ) - 1) ≤ anchorRes a j (a i j) := by
  have hk' : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
    linarith
  unfold anchorRes
  refine le_mul_of_one_le_right (by positivity) ?_
  have := Finset.single_le_sum (f := fun l => if a l j = a i j then (1 : ℝ) else 0)
    (fun l _ => indicator_nonneg _ _) (mem_erase.mpr ⟨h.symm, mem_univ i⟩)
  simpa using this

/-- **The payoff floor.** If every player reserves `t` with the distributions of (3.3),
then each player `i` can earn at least `v = (t/(k-1))^(k-1)` times `A i (a i)`. -/
theorem floor_of_reserve {A : ι → Pure α → ℝ} (hA : ∀ i s, 0 ≤ A i s)
    (a : ι → Pure α) (hk : 2 ≤ Fintype.card ι) {t : ℝ} (ht : 0 ≤ t)
    {x : Mixed α} (hx : Dist x) (hres : ∀ j c, t * anchorRes a j c ≤ x j c) (i : ι) :
    (t / ((Fintype.card ι : ℝ) - 1)) ^ (Fintype.card ι - 1) * A i (a i) ≤
      dev A x i (a i i) := by
  have hk' : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
    linarith
  refine dev_floor hA hx i (a i) (by positivity) fun j hj => ?_
  calc t / ((Fintype.card ι : ℝ) - 1) = t * (1 / ((Fintype.card ι : ℝ) - 1)) := by ring
    _ ≤ t * anchorRes a j (a i j) := mul_le_mul_of_nonneg_left (anchorRes_ge a hk hj) ht
    _ ≤ x j (a i j) := hres j _

end Lemmata.RelativeNash.Multi
