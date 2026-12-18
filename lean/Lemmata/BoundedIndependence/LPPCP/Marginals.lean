module

public import Lemmata.BoundedIndependence.LPPCP.Theorem

/-! Equivalence of the Walsh-moment hypothesis and uniform Boolean marginals. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Finset
namespace LPPCP
variable {X : Type} [Fintype X] {m t : ℕ} {μ : Law X} {w : X → Cube m}

/-- Each assignment on each set of at most `t` coordinates has probability
`2^(-|S|)`. The pattern `z` outside `S` is ignored. -/
def Marginals (μ : Law X) (w : X → Cube m) (t : ℕ) : Prop :=
  ∀ S : Mask m, S.card ≤ t → ∀ z : Cube m,
    μ.avg (fun x => if ∀ i ∈ S, w x i = z i then 1 else 0) = ((2:ℝ)^S.card)⁻¹

private lemma indicator_expansion (S : Mask m) (z : Cube m) :
    2^S.card * μ.avg (fun x => if ∀ i ∈ S, w x i = z i then 1 else 0) =
      ∑ T ∈ S.powerset, μ.avg (fun x => chi T (w x)) * chi T z := by
  simp only [← Law.mul,← Law.sum,← Law.smul]
  apply μ.congr; intro x
  simp only [chi,← prod_mul_distrib,← prod_one_add]
  split
  next h =>
    have he (i) (hi : i ∈ S) : 1 + bit (w x i) * bit (z i) = 2 := by
      rw [h i hi,← pow_two,bit_sq]; norm_num
    rw [prod_congr rfl he,prod_const,mul_one]
  next h =>
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    rw [mul_zero]; symm; apply prod_eq_zero hi
    cases hx : w x i <;> cases hz : z i <;> simp_all [bit]

lemma uniform_iff_marginals : UniformTo μ w t ↔ Marginals μ w t := by
  constructor
  · intro h S hs z
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^S.card ≠ 0)
    rw [indicator_expansion,mul_inv_cancel₀ (by positivity)]
    rw [sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro T ht hn; rw [h T ((card_le_card (mem_powerset.mp ht)).trans hs) hn,zero_mul]
  · intro h S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hs hn
      have he := indicator_expansion (μ := μ) (w := w) S (fun _ => false)
      rw [h S hs,mul_inv_cancel₀ (by positivity),← add_sum_erase _ _ (mem_powerset_self S),
        sum_eq_single_of_mem ∅ (by simp [Ne.symm hn])] at he
      · simpa [chi,bit] using he.symm
      · intro T ht hn'
        obtain ⟨hne,ht⟩ := mem_erase.mp ht
        have hl := mem_powerset.mp ht
        rw [ih T ⟨hl,fun h => hne (Subset.antisymm hl h)⟩ ((card_le_card hl).trans hs) hn',zero_mul]

/-- Theorem 1 with the literal marginal-probability hypothesis. -/
theorem separated_marginals {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ {m : ℕ}, t ≤ m →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X} {ν : Law Y} {u : X → Cube m} {v : Y → Cube m},
        Marginals μ u t → Marginals ν v t → (∀ x y, η ≤ dist (u x) (v y) / m) →
        (∀ x y, 0 ≤ slack u v η x y) ∧ RankLB (slack u v η) (Real.exp (c*(t:ℝ)^(1/7:ℝ))) := by
  simpa only [uniform_iff_marginals] using separated_supports hη hη'
end LPPCP
