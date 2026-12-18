module

public import Lemmata.PerfectComm.Separator.Resample

/-! A union bound over all pairs of subsets. It is important that the
reference indices may themselves depend on the entire sample. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator.Fast.Law
open Classical
variable {Ω A : Type} [Fintype Ω] [Fintype A] (μ : Law Ω)

lemma binomial (A : Type) [Fintype A] (x : ℝ) :
    ∑ S : Finset A, x^S.card = (1+x)^(Nat.card A) := by
  simpa [Nat.card_eq_fintype_card] using
    (Finset.prod_one_add (f:=fun _ : A => x) Finset.univ).symm

lemma double_sum (A : Type) [Fintype A] (x : ℝ) (r : ℕ) :
    (∑ JT : Finset A × Finset A, x^r * (x^JT.1.card*x^JT.2.card)) =
      x^r * (1+x)^(2*Nat.card A) := by
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  change x^r * (∑ J : Finset A, ∑ T : Finset A, x^J.card*x^T.card) = _
  rw [← Finset.sum_mul_sum,
    binomial,←pow_add,two_mul]

lemma choose_after {x : ℝ} (pos : 0 ≤ x) (le : x ≤ 1) (r k : ℕ)
    (U : Set A → (A → Ω) → Set Ω)
    (cap : ∀ J, J.ncard ≤ k → ∀ w, μ.pr (U J w) ≤ x^2)
    (free : ∀ J, ∀ i ∉ J, ∀ w y, U J (Function.update w i y) = U J w) :
    (μ.iid A).pr {w | ∃ J, J.ncard ≤ k ∧
        J.ncard+r < {i | i ∉ J ∧ w i ∈ U J w}.ncard} ≤ x^r * (1+x)^(2*Nat.card A) := by
  let D (J T : Finset A) :=
    {w : A → Ω | J.card ≤ k ∧ Disjoint (J : Set A) (T : Set A) ∧
      J.card+r ≤ T.card ∧ ∀ i ∈ T, w i ∈ U J w}
  have bd (J T : Finset A) :
      (μ.iid A).pr (D J T) ≤ x^r*(x^J.card*x^T.card) := by
    by_cases non : (D J T).Nonempty
    · obtain ⟨_,jk,dis,sz,_⟩ := non
      have sub : D J T ⊆ {w | ∀ i ∈ (T : Set A), w i ∈ U J w} := fun _ h => h.2.2.2
      have bound := μ.conditional (U J) (T : Set A) (sq_nonneg x)
        (cap J (by rw [Set.ncard_coe_finset]; exact jk))
        (fun i hi => free _ i (fun e => Set.disjoint_left.mp dis e hi))
      refine ((μ.iid A).mono sub).trans (bound.trans ?_)
      rw [Set.ncard_coe_finset,←pow_mul,←pow_add,←pow_add]
      exact pow_le_pow_of_le_one pos le (by omega)
    · rw [Set.not_nonempty_iff_eq_empty.mp non,empty]
      positivity
  let E := fun jt : Finset A × Finset A => D jt.1 jt.2
  have sub : {w | ∃ J, J.ncard ≤ k ∧
      J.ncard+r < {i | i ∉ J ∧ w i ∈ U J w}.ncard} ⊆ ⋃ j, E j := by
    rintro w ⟨J,jk,many⟩
    let T := {i | i ∉ J ∧ w i ∈ U J w}
    apply Set.mem_iUnion.mpr
    refine ⟨(J.toFinite.toFinset,T.toFinite.toFinset),?_⟩
    change _ ≤ k ∧ Disjoint _ _ ∧ _ ≤ _ ∧ ∀ i ∈ T.toFinite.toFinset, _
    simp only [Set.Finite.coe_toFinset,Set.Finite.mem_toFinset,
      ← Set.ncard_eq_toFinset_card]
    exact ⟨jk,Set.disjoint_left.mpr fun _ hj ht => ht.1 hj,many.le,fun _ h => h.2⟩
  rw [←double_sum]
  exact ((μ.iid A).mono sub).trans (((μ.iid A).union_sum E).trans
    (Finset.sum_le_sum fun jt _ => bd _ _))

end Lemmata.PerfectComm.Separator.Fast.Law
