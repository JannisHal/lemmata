module

public import Lemmata.PerfectComm.Separator.Law
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Conditional independence on a finite sample space. We swap one
coordinate with a fresh observation, without dividing by the probability of
any conditioning event. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator.Fast.Law
open Classical
variable {Ω A : Type} [Fintype Ω] [Fintype A] (μ : Law Ω)

def iid (A : Type) [Fintype A] : Law (A → Ω) where
  wt w := ∏ i, μ.wt (w i)
  pos w := Finset.prod_nonneg (fun _ _ => μ.pos _)
  norm := by
    have eq := Fintype.prod_sum (κ:=fun _ : A => Ω) (fun _ x => μ.wt x)
    simpa [μ.norm] using eq.symm

lemma swap_weight (w : A → Ω) (i : A) (x : Ω) :
    (μ.iid A).wt w * μ.wt x = (μ.iid A).wt (Function.update w i x) * μ.wt (w i) := by
  let T := Finset.univ.erase i
  have eq : ∏ j ∈ T, μ.wt (Function.update w i x j) = ∏ j ∈ T, μ.wt (w j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (∏ j, μ.wt (w j)) * μ.wt x = (∏ j, μ.wt (Function.update w i x j)) * μ.wt (w i)
  rw [← Finset.mul_prod_erase _ (fun j => μ.wt (w j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => μ.wt (Function.update w i x j)) (Finset.mem_univ i),
    eq,Function.update_self]
  ring

lemma resample (D : Set (A → Ω)) (i : A) :
    (μ.iid A).pr D =
    ∑ w : A → Ω, (μ.iid A).wt w * μ.pr {x | Function.update w i x ∈ D} := by
  let f : (A → Ω) × Ω → (A → Ω) × Ω := fun z => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive f := by
    rintro ⟨w,x⟩
    simp [f,Function.update_idem]
  let g : (A → Ω) × Ω → ℝ :=
    fun z => if z.1 ∈ D then (μ.iid A).wt z.1 * μ.wt z.2 else 0
  calc
    _ = ∑ z, g z := by
      rw [Fintype.sum_prod_type]
      unfold pr
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w ∈ D
      · simp [g,hw,← Finset.mul_sum,μ.norm]
      · simp [g,hw]
    _ = ∑ z, g (f z) := (Equiv.sum_comp (inv.toPerm f) g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      unfold pr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp [g,f,← μ.swap_weight w i x]

lemma conditional (U : (A → Ω) → Set Ω) (T : Set A) {p : ℝ} (pos : 0 ≤ p)
    (cap : ∀ w, μ.pr (U w) ≤ p)
    (free : ∀ i ∈ T, ∀ w x, U (Function.update w i x) = U w) :
    (μ.iid A).pr {w | ∀ i ∈ T, w i ∈ U w} ≤ p^T.ncard := by
  induction T,T.toFinite using Set.Finite.induction_on with
  | empty => simp [all]
  | @insert i T out _ ih =>
    let F := {w : A → Ω | ∀ j ∈ T, w j ∈ U w}
    have old : (μ.iid A).pr F ≤ p^T.ncard := ih fun j hj => free j (Set.mem_insert_of_mem _ hj)
    have eq (w : A → Ω) (x : Ω) :
        (∀ j ∈ insert i T, Function.update w i x j ∈ U (Function.update w i x)) ↔
        x ∈ U w ∧ w ∈ F := by
      rw [free i (Set.mem_insert _ _) w x,Set.forall_mem_insert,Function.update_self]
      refine and_congr Iff.rfl ?_
      have dif (j) (hj : j ∈ T) : j ≠ i := by rintro rfl; contradiction
      exact ⟨fun h j hj => by simpa [Function.update_of_ne (dif _ hj)] using h j hj,
        fun h j hj => by rw [Function.update_of_ne (dif _ hj)]; exact h j hj⟩
    rw [Set.ncard_insert_of_notMem out,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right old pos)
    rw [μ.resample _ i]
    unfold pr
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : w ∈ F
    · simp only [Set.mem_ofPred,eq w,hw,and_true,ite_true]
      exact mul_le_mul_of_nonneg_left (cap w) ((μ.iid A).pos w)
    · simp only [Set.mem_ofPred,eq w,hw]
      simp

lemma single (i : A) (U : (A → Ω) → Set Ω) {p : ℝ} (pos : 0 ≤ p)
    (cap : ∀ w, μ.pr (U w) ≤ p)
    (free : ∀ w x, U (Function.update w i x) = U w) :
    (μ.iid A).pr {w | w i ∈ U w} ≤ p := by
  have h := μ.conditional U {i} pos cap (by rintro j rfl; exact free)
  simpa using h

end Lemmata.PerfectComm.Separator.Fast.Law
