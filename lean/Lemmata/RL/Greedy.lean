module

public import Lemmata.RL.Rows

@[expose] public section

namespace Lemmata.RL

open Function Filter
open scoped Topology

variable {S A : Type*} [Fintype A] [Nonempty A]

lemma greedyValues_le (q : QTable S A) (s : S) (a : A) : greedyValues q s ≤ q (s, a) :=
  Finset.inf'_le _ (Finset.mem_univ a)

lemma exists_greedy_action (q : QTable S A) (s : S) : ∃ a : A, q (s, a) = greedyValues q s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : A => q (s, a))
  exact ⟨a, ha.symm⟩

/-- Finite nonempty action sets admit a stationary greedy selector, with arbitrary ties. -/
theorem exists_greedy (q : QTable S A) : ∃ π : S → A, IsGreedy π q := by
  classical
  exact ⟨fun s => (exists_greedy_action q s).choose,
    fun s => (exists_greedy_action q s).choose_spec⟩

lemma greedyValues_mono : Monotone (greedyValues (S := S) (A := A)) := by
  intro q w hqw s
  obtain ⟨a, ha⟩ := exists_greedy_action w s
  rw [← ha]
  exact (greedyValues_le q s a).trans (hqw (s, a))

variable [Fintype S]

private lemma greedyValues_sub_le (q w : QTable S A) (s : S) :
    greedyValues q s - greedyValues w s ≤ ‖q - w‖ := by
  obtain ⟨a, ha⟩ := exists_greedy_action w s
  calc
    greedyValues q s - greedyValues w s ≤ q (s, a) - w (s, a) := by
      rw [← ha]; exact sub_le_sub_right (greedyValues_le q s a) _
    _ ≤ |q (s, a) - w (s, a)| := le_abs_self _
    _ ≤ ‖q - w‖ := by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (q - w) (s, a)

/-- Taking the minimum along the action coordinate is nonexpansive in the sup norm. -/
theorem greedyValues_nonexpansive (q w : QTable S A) : ‖greedyValues q - greedyValues w‖ ≤ ‖q - w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  refine ⟨?_, greedyValues_sub_le q w s⟩
  have h := greedyValues_sub_le w q s
  rw [norm_sub_rev w q] at h
  linarith only [h]

omit [Fintype S] in
@[simp] lemma greedyValues_zero : greedyValues (0 : QTable S A) = 0 := by
  funext s
  obtain ⟨a, ha⟩ := exists_greedy_action (0 : QTable S A) s
  exact ha.symm

lemma norm_greedyValues_le (q : QTable S A) : ‖greedyValues q‖ ≤ ‖q‖ := by
  simpa only [greedyValues_zero, sub_zero] using greedyValues_nonexpansive q 0

/-- In a finite model, eventually *every* greedy selector of a converging sequence
is greedy at its limit. Ties at the limit need not be broken consistently. -/
theorem eventually_greedy_limit {q : ℕ → QTable S A} {u : QTable S A}
    (hq : Tendsto q atTop (𝓝 u)) :
    ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n) → IsGreedy π u := by
  have h : ∀ᶠ n in atTop, ∀ i j : S × A, u i < u j → q n i < q n j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hlt : u i < u j
    · exact (Tendsto.eventually_lt (tendsto_pi_nhds.mp hq i)
        (tendsto_pi_nhds.mp hq j) hlt).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ h' => (hlt h').elim
  filter_upwards [h] with n hn
  intro π hπ s
  apply le_antisymm _ (greedyValues_le u s _)
  obtain ⟨a, ha⟩ := exists_greedy_action u s
  rw [← ha]
  by_contra! hgt
  have hlt := hn (s,a) (s,π s) hgt
  rw [hπ s] at hlt
  exact (greedyValues_le (q n) s a).not_gt hlt

section Order

variable {I : Type*} [Fintype I] {F : (I → ℝ) → (I → ℝ)} {k : NNReal}

lemma fixed_le_of_map_le (hc : ContractingWith k F) (hm : Monotone F)
    {x z : I → ℝ} (hx : F x ≤ x) (hz : IsFixedPt F z) : z ≤ x := by
  have hiter : ∀ n : ℕ, (F^[n] x) ≤ x := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (hm ih).trans hx
  have ht : Tendsto (fun n => F^[n] x) atTop (𝓝 z) := by
    rw [hc.fixedPoint_unique hz]
    exact hc.tendsto_iterate_fixedPoint x
  intro i
  exact le_of_tendsto (tendsto_pi_nhds.mp ht i) (Eventually.of_forall fun n => hiter n i)

lemma le_fixed_of_le_map (hc : ContractingWith k F) (hm : Monotone F)
    {x z : I → ℝ} (hx : x ≤ F x) (hz : IsFixedPt F z) : x ≤ z := by
  have hiter : ∀ n : ℕ, x ≤ (F^[n] x) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hx.trans (hm ih)
  have ht : Tendsto (fun n => F^[n] x) atTop (𝓝 z) := by
    rw [hc.fixedPoint_unique hz]
    exact hc.tendsto_iterate_fixedPoint x
  intro i
  exact ge_of_tendsto (tendsto_pi_nhds.mp ht i) (Eventually.of_forall fun n => hiter n i)

end Order

end Lemmata.RL
