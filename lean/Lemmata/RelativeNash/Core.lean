module

public import Lemmata.RelativeNash.FixedPoint.Kakutani
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
Ordinary relative approximate Nash equilibria in finite nonnegative games.
Both payoff arrays take the player's own action first, so the second one is
the transpose of the conventional column matrix. We use the finite family
of pure-deviation inequalities, avoiding any division by a best response.
-/

noncomputable section

namespace Lemmata.RelativeNash

open Lemmata.RelativeNash.FixedPoint
open Finset Set

variable {I J : Type} [Fintype I] [Fintype J]

/-- The probability simplex as a convex subset of the ambient real vector space. -/
def distSet (α : Type) [Fintype α] : Set (α → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

lemma point_mem [DecidableEq I] (i : I) :
    (fun j => if i = j then (1 : ℝ) else 0) ∈ distSet I := by
  refine ⟨fun j => ?_, by simp⟩
  change 0 ≤ if i = j then (1 : ℝ) else 0
  split <;> simp

lemma convex_dist (α : Type) [Fintype α] : Convex ℝ (distSet α) := by
  intro p hp q hq a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

lemma closed_dist (α : Type) [Fintype α] : IsClosed (distSet α) := by
  change IsClosed ({p : α → ℝ | ∀ i, 0 ≤ p i} ∩ {p | ∑ i, p i = 1})
  apply IsClosed.inter
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (by fun_prop) continuous_const

lemma compact_dist (α : Type) [Fintype α] : IsCompact (distSet α) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : α → ℝ)) (b := 1)) (closed_dist α)
  intro p hp
  refine ⟨hp.1, fun i => ?_⟩
  change p i ≤ 1
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ _)

def avg (p u : I → ℝ) : ℝ := ∑ i, p i * u i

def vals (A : I → J → ℝ) (q : J → ℝ) : I → ℝ :=
  fun i => avg q (A i)

def replies (u : I → ℝ) : Set (I → ℝ) :=
  {p | p ∈ distSet I ∧ ∀ i, u i ≤ avg p u}

def Good (ε : ℝ) (A : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) : Prop :=
  ∀ i, (1 - ε) * vals A q i ≤ avg p (vals A q)

def RelativeANE (ε : ℝ) (A : I → J → ℝ) (B : J → I → ℝ)
    (x : I → ℝ) (y : J → ℝ) : Prop :=
  x ∈ distSet I ∧ y ∈ distSet J ∧ Good ε A x y ∧ Good ε B y x

def AdditiveANE (δ : ℝ) (A : I → J → ℝ) (B : J → I → ℝ)
    (x : I → ℝ) (y : J → ℝ) : Prop :=
  x ∈ distSet I ∧ y ∈ distSet J ∧
  (∀ i, vals A y i ≤ avg x (vals A y) + δ) ∧
  (∀ j, vals B x j ≤ avg y (vals B x) + δ)

theorem avg_mix (p q u : I → ℝ) (a b : ℝ) :
    avg (a • p + b • q) u = a * avg p u + b * avg q u := by
  simp only [avg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, Finset.mul_sum]

lemma convex_replies (u : I → ℝ) : Convex ℝ (replies u) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_dist I hp.1 hq.1 ha hb hab, ?_⟩
  intro i
  rw [avg_mix]
  calc
    u i = a * u i + b * u i := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hp.2 i) ha)
      (mul_le_mul_of_nonneg_left (hq.2 i) hb)

lemma replies_nonempty [Nonempty I] (u : I → ℝ) : (replies u).Nonempty := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  refine ⟨_, point_mem i, ?_⟩
  intro j
  simpa [avg, ite_mul] using hi j (Finset.mem_univ _)

lemma closed_replies {X : Type} [TopologicalSpace X] (p u : X → I → ℝ)
    (hp : Continuous p) (hu : Continuous u) :
    IsClosed {z : X | p z ∈ replies (u z)} := by
  change IsClosed ({z : X | p z ∈ distSet I} ∩
    {z : X | ∀ i, u z i ≤ avg (p z) (u z)})
  apply IsClosed.inter ((closed_dist I).preimage hp)
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_le ?_ ?_
  · fun_prop
  · unfold avg
    fun_prop

/-- Finite bimatrix Nash existence, via the installed proof of Kakutani. -/
theorem nash [Nonempty I] [Nonempty J] (A : I → J → ℝ) (B : J → I → ℝ) :
    ∃ (p : I → ℝ) (q : J → ℝ), p ∈ replies (vals A q) ∧ q ∈ replies (vals B p) := by
  classical
  let S := distSet I ×ˢ distSet J
  let f : S → Set ((I → ℝ) × (J → ℝ)) :=
    fun z => replies (vals A z.1.2) ×ˢ replies (vals B z.1.1)
  have hc : Convex ℝ S := (convex_dist I).prod (convex_dist J)
  have hk : IsCompact S := (compact_dist I).prod (compact_dist J)
  have hn : S.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨(_, _), point_mem i, point_mem j⟩
  have hg : closedGraph f := by
    change IsClosed
      ({z : S × ((I → ℝ) × (J → ℝ)) | z.2.1 ∈ replies (vals A z.1.1.2)} ∩
       {z : S × ((I → ℝ) × (J → ℝ)) | z.2.2 ∈ replies (vals B z.1.1.1)})
    apply IsClosed.inter
    · apply closed_replies (X := S × ((I → ℝ) × (J → ℝ))) (fun z => z.2.1) (fun z => vals A z.1.1.2)
      · fun_prop
      · unfold vals avg
        fun_prop
    · apply closed_replies (X := S × ((I → ℝ) × (J → ℝ))) (fun z => z.2.2) (fun z => vals B z.1.1.1)
      · fun_prop
      · unfold vals avg
        fun_prop
  have hv : ∀ z, f z ⊆ S ∧ Convex ℝ (f z) ∧ (f z).Nonempty := by
    intro z
    exact ⟨fun _ h => ⟨h.1.1, h.2.1⟩, (convex_replies _).prod (convex_replies _),
      (replies_nonempty _).prod (replies_nonempty _)⟩
  obtain ⟨z, hz⟩ := kakutani_fixed_point S hc hk hn f hg hv
  exact ⟨z.1.1, z.1.2, hz⟩


def mix (t : ℝ) (p a : I → ℝ) : I → ℝ := (1-t) • p + t • a

/-- The transformed matrix looks only at the opponent's reserved distribution. -/
def transformed (A : I → J → ℝ) (t : ℝ) (b : J → ℝ) : I → J → ℝ :=
  fun i j => (1-t) * A i j + t * avg b (A i)

lemma mix_dist {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {p a : I → ℝ}
    (hp : p ∈ distSet I) (ha : a ∈ distSet I) : mix t p a ∈ distSet I :=
  convex_dist I hp ha (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)

lemma mix_lower {t : ℝ} (ht' : t ≤ 1) {p : I → ℝ}
    (hp : p ∈ distSet I) (a : I → ℝ) (i : I) : t * a i ≤ mix t p a i :=
  le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht') (hp.1 i))

omit [Fintype I] in
lemma vals_transformed (A : I → J → ℝ) (t : ℝ) (b : J → ℝ) {q : J → ℝ}
    (hq : q ∈ distSet J) : vals (transformed A t b) q = vals A (mix t q b) := by
  ext i
  unfold vals mix
  rw [avg_mix]
  simp only [avg, transformed, mul_add, sum_add_distrib]
  rw [← Finset.sum_mul, hq.2, one_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma payoff_nonnegative {A : I → J → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {p : I → ℝ} {q : J → ℝ} (hp : p ∈ distSet I) (hq : q ∈ distSet J) :
    0 ≤ avg p (vals A q) :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (Finset.sum_nonneg fun j _ => mul_nonneg (hq.1 j) (hA i j))

lemma good_of_reply {A : I → J → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {a p : I → ℝ} {y : J → ℝ}
    (ha : a ∈ distSet I) (hy : y ∈ distSet J) (hp : p ∈ replies (vals A y)) :
    Good t A (mix t p a) y := by
  intro i
  unfold mix
  rw [avg_mix]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hp.2 i) (sub_nonneg.mpr ht'))
    (mul_nonneg ht (payoff_nonnegative hA ha hy))

/-- The obstruction to spreading. Any two distributions can simultaneously be
reserved to weight t in an ordinary relative t-approximate Nash equilibrium. -/
theorem reserve [Nonempty I] [Nonempty J] {A : I → J → ℝ} {B : J → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j i, 0 ≤ B j i)
    {a : I → ℝ} {b : J → ℝ} (ha : a ∈ distSet I) (hb : b ∈ distSet J)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ x y, RelativeANE t A B x y ∧ (∀ i, t * a i ≤ x i) ∧ (∀ j, t * b j ≤ y j) := by
  obtain ⟨p, q, hp, hq⟩ := nash (transformed A t b) (transformed B t a)
  have hpd := hp.1
  have hqd := hq.1
  have hx := mix_dist ht ht' hpd ha
  have hy := mix_dist ht ht' hqd hb
  rw [vals_transformed _ _ _ hqd] at hp
  rw [vals_transformed _ _ _ hpd] at hq
  exact ⟨mix t p a, mix t q b,
    ⟨hx, hy, good_of_reply hA ht ht' ha hy hp, good_of_reply hB ht ht' hb hx hq⟩,
    mix_lower ht' hpd a, mix_lower ht' hqd b⟩


/-- A block has at least as much probability as any one of its members.
This one-sided consequence already contradicts properties A and B. -/
theorem no_spreading [Nonempty I] [Nonempty J] {A : I → J → ℝ} {B : J → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j i, 0 ≤ B j i)
    {t c cap : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c)
    (j : J)
    (incentive : ∀ y ∈ distSet J, ∃ i, c * y j ≤ vals A y i)
    (upper : ∀ x y, RelativeANE t A B x y → ∀ i, vals A y i ≤ cap) :
    c * t ≤ cap := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x, y, h, _, hy⟩ :=
    reserve hA hB (point_mem i) (point_mem j) ht ht'
  obtain ⟨k, hk⟩ := incentive y h.2.1
  have mass : t ≤ y j := by simpa using hy j
  exact (mul_le_mul_of_nonneg_left mass hc).trans (hk.trans (upper x y h k))

/-- The nonzero case is achieved by reserving the column of a maximum entry,
after dividing the matrix by that entry. -/
def Anchor (A : I → J → ℝ) (b : J → ℝ) : Prop :=
  (∀ i j, A i j = 0) ∨ ∃ i, 1 ≤ avg b (A i)

omit [Fintype I] in
lemma anchor_of_entry [DecidableEq J] {A : I → J → ℝ} {i : I} {j : J}
    (h : A i j = 1) : Anchor A (fun k => if j = k then 1 else 0) := by
  right
  exact ⟨i, by simp [avg, ite_mul, h]⟩

private lemma scalar_transfer {t r u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : t ≤ r) (hu : r ≤ u + t^2) : (1 - 2*t)*r ≤ (1-t)*u := by
  nlinarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hr ht, mul_nonneg ht (sq_nonneg t)]

lemma good_of_additive [Nonempty I] {A : I → J → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 2*t ≤ 1) {a p : I → ℝ} {b q : J → ℝ}
    (ha : a ∈ distSet I) (hb : b ∈ distSet J) (hq : q ∈ distSet J)
    (hbA : Anchor A b)
    (hadd : ∀ i, vals (transformed A t b) q i ≤
      avg p (vals (transformed A t b) q) + t^2) :
    Good (2*t) A (mix t p a) (mix t q b) := by
  classical
  rcases hbA with hz | ⟨i, hi⟩
  · intro j
    simp [vals, avg, hz]
  rw [vals_transformed _ _ _ hq] at hadd
  have ht1 : t ≤ 1 := by linarith
  let y := mix t q b
  have hy : y ∈ distSet J := mix_dist ht ht1 hq hb
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (vals A y) Finset.univ_nonempty
  have hir : t ≤ vals A y i := by
    change t ≤ avg ((1-t) • q + t • b) (A i)
    rw [avg_mix]
    have hn : 0 ≤ avg q (A i) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hq.1 j) (hA i j)
    exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr ht1) hn)
      (by simpa using mul_le_mul_of_nonneg_left hi ht)
  have hr := hir.trans (hk i (Finset.mem_univ _))
  intro j
  change (1-2*t) * vals A y j ≤ avg ((1-t) • p + t • a) (vals A y)
  rw [avg_mix]
  exact (mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ _)) (sub_nonneg.mpr ht')).trans
    (le_add_of_le_of_nonneg (scalar_transfer ht ht1 hr (hadd k))
      (mul_nonneg ht (payoff_nonnegative hA ha hy)))

/-- At ε = 2t, any additive ε²/4 equilibrium of the transformed
game decodes by the two affine mixtures. Zero matrices are allowed. -/
theorem additive_to_relative [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} {B : J → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j i, 0 ≤ B j i)
    {a : I → ℝ} {b : J → ℝ} (ha : a ∈ distSet I) (hb : b ∈ distSet J)
    (hbA : Anchor A b) (haB : Anchor B a)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 2*t ≤ 1) {p : I → ℝ} {q : J → ℝ}
    (h : AdditiveANE (t^2) (transformed A t b) (transformed B t a) p q) :
    RelativeANE (2*t) A B (mix t p a) (mix t q b) := by
  have ht1 : t ≤ 1 := by linarith
  exact ⟨mix_dist ht ht1 h.1 ha, mix_dist ht ht1 h.2.1 hb,
    good_of_additive hA ht ht' ha hb h.2.1 hbA h.2.2.1,
    good_of_additive hB ht ht' hb ha h.1 haB h.2.2.2⟩

end Lemmata.RelativeNash
