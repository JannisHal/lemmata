module

public import Lemmata.BatchedCrossProduct.Projection
public import Lemmata.BatchedCrossProduct.Gram

@[expose] public section

set_option autoImplicit false

namespace Lemmata.BatchedCrossProduct

open Matrix Lemmata.TensorRank

variable {K : Type*} [Field K]

private theorem choose_charts (a : Fin 9 → Fin 3 → K) (i j : Fin 9) :
    ∃ p n : Fin 9 → Fin 3 → K, (∀ k, crossProduct (p k) (n k) = a k) ∧ n i = n j := by
  obtain ⟨x, y, z, hi, hj⟩ := common_chart (a i) (a j)
  choose u _ t hu _ using fun k => common_chart (a k) (a k)
  refine ⟨fun k => if k = i then x else if k = j then y else u k,
    fun k => if k = i ∨ k = j then z else t k, ?_, by simp⟩
  intro k
  by_cases h : k = i
  · simpa [h] using hi
  by_cases h' : k = j
  · subst k; simpa [h] using hj
  simpa [h,h'] using hu k

private theorem self_rows {b c : Fin 6 → K} {p n : Fin 3 → K} (h2 : (2 : K) ≠ 0)
    (h : mixed b c p n = 2 ∧ mixed b c n p = -2 ∧ mixed b c n n = 0) :
    project p b ⬝ᵥ project n c ≠ 0 ∧
    project p c ⬝ᵥ project n b = -(project p b ⬝ᵥ project n c) ∧
    project n b ⬝ᵥ project n c = 0 := by
  obtain ⟨e,f,g⟩ := h
  unfold mixed at e f g
  rw [dotProduct_comm (project n b), dotProduct_comm (project n c)] at f
  rw [dotProduct_comm (project n c)] at g
  have hs : project p c ⬝ᵥ project n b = -(project p b ⬝ᵥ project n c) := by
    linear_combination -e - f
  refine ⟨fun hz => h2 ?_, hs, ?_⟩
  · linear_combination -e - 2*hs + 3*hz
  · linear_combination -g

/-- A nine-term decomposition determines nonzero diagonal minors. For each pair
the mixed minors satisfy the equality giving the off-diagonal trace product. -/
theorem saturated_minors (h2 : (2 : K) ≠ 0) (w : Fin 9 → K)
    (v : Fin 9 → (k : Fin 3) → Shape k → K)
    (ht : tensor K = fun x => ∑ i, w i * Tensor.pure (v i) x) (i j : Fin 9) :
    (v i 0 ⬝ᵥ columnNormal (v i 1)) ≠ 0 ∧
      (i ≠ j →
        4 * (v i 0 ⬝ᵥ columnNormal (v j 1)) * (v j 0 ⬝ᵥ columnNormal (v i 1)) =
          (v i 0 ⬝ᵥ columnNormal (v i 1)) * (v j 0 ⬝ᵥ columnNormal (v j 1))) := by
  let b (k : Fin 9) := v k 1
  let c (k : Fin 9) (t : Fin 6) := w k * v k 2 t
  obtain ⟨p, n, hchart, hn⟩ := choose_charts (fun k => v k 0) i j
  have eqs := chart_equations h2 w v ht p n hchart
  have self (k : Fin 9) := self_rows (b := b k) (c := c k) (p := p k) (n := n k) h2
    (by simpa using eqs k k)
  have minor (s t : Fin 9) : v s 0 ⬝ᵥ columnNormal (v t 1) =
      wedge (project (p s) (b t)) (project (n s) (b t)) := by
    rw [← hchart s, projected_minor]
  simp only [minor, hn]
  obtain ⟨hai, hsi, hzi⟩ := self i
  obtain ⟨haj, hsj, hzj⟩ := self j
  rw [hn] at hai hsi hzi
  refine ⟨wedge_ne_of_self hai hsi hzi, ?_⟩
  intro hij
  have cross (s t : Fin 9) (hst : s ≠ t) :
      mixed (b s) (c t) (n s) (p t) = 0 ∧ mixed (b s) (c t) (n s) (n t) = 0 := by
    simpa only [ite_eq_right hst, neg_zero] using (eqs s t).2
  obtain ⟨e, _⟩ := cross i j hij
  obtain ⟨f, g⟩ := cross j i hij.symm
  rw [hn] at e g
  unfold mixed at e f g
  rw [dotProduct_comm (project (n j) (b i)), dotProduct_comm (project (n j) (c j))] at e
  rw [dotProduct_comm (project (n j) (b j)), dotProduct_comm (project (n j) (c i))] at f
  rw [dotProduct_comm (project (n j) (c i))] at g
  apply pair_minors _ _ _ _ _ _ _ _ _ _ hai haj hsi hsj hzi hzj
  · linear_combination -g
  · linear_combination f
  · linear_combination e

/-- The matrix with image spanned by a and kernel the column plane with normal b. -/
def projector (a b : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j => a i * b j / (a ⬝ᵥ b)

private theorem trace_projectors (a b c d : Fin 3 → K) :
    trace (projector a b * projector c d) =
      (a ⬝ᵥ d) * (c ⬝ᵥ b) / ((a ⬝ᵥ b) * (c ⬝ᵥ d)) := by
  simp only [trace, diag, Matrix.mul_apply, projector, dotProduct, Fin.sum_univ_three,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- Saturation of the two-column Koszul bound forces a root of the quadratic. -/
def SaturatedImpliesRoot (K : Type*) [Field K] : Prop :=
  (2 : K) ≠ 0 → (3 : K) ≠ 0 → (tensor K).RankLE 9 → ∃ s : K, 3 * s^2 + 1 = 0

theorem saturated_implies_root : SaturatedImpliesRoot K := by
  intro h2 h3 ⟨w,v,ht⟩
  apply root_of_trace_gram h2 h3 (fun i => projector (v i 0) (columnNormal (v i 1)))
  intro i j
  rw [trace_projectors]
  obtain ⟨hi, h⟩ := saturated_minors h2 w v ht i j
  by_cases e : i = j
  · subst j
    simp [hi]
  · rw [ite_eq_right e, div_eq_div_iff (mul_ne_zero hi (saturated_minors h2 w v ht j j).1)
        (show (4 : K) ≠ 0 from by convert mul_ne_zero h2 h2 using 1; norm_num)]
    linear_combination h e

end Lemmata.BatchedCrossProduct
