module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Code
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Transfer

/-! Unconditional existence of hard rank-m matroids on 2m elements. The random
code proof is separate from the explicit, efficiently decoded codes on paper. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real Finset
namespace LPPCP.Bases
variable {k m d t : ℕ} {A : System k m} {b : Cube m}

lemma shifted (hp : ∀ x y, x ≠ y → 2*(d:ℝ) ≤ dist (eval A x) (eval A y)) (hw : wt b = d)
    (hd : d ≤ m) : Nonempty (Realization (rhs A b) (eval A) d) := by
  have shift (x y) : dist (rhs A b x) (rhs A b y) = dist (eval A x) (eval A y) := by
    apply sum_congr rfl; intro i _; simp only [rhs,xor]
    cases b i <;> cases eval A x i <;> cases eval A y i <;> rfl
  have self (x) : dist (rhs A b x) (eval A x) = d := by
    rw [← hw]; apply sum_congr rfl; intro i _; simp only [rhs,xor]
    cases b i <;> cases eval A x i <;> rfl
  apply realize hd _ _ (fun i => ⟨i,self i⟩)
  · intro x y he; rw [shift]; exact hp _ _ he
  · intro x y
    by_cases h : x = y
    · subst y; exact (self x).ge
    have he := dist_triangle (rhs A b x) (eval A y) (rhs A b y)
    rw [shift,dist_symm (eval A y),self] at he; linarith [hp x y h]

lemma take_shift (hd : d ≤ m) : ∃ b : Cube m, wt b = d := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (show d ≤ (univ : Finset (Fin m)).card by simpa using hd)
  let b := fun i => decide (i ∈ S)
  have he : support b = S := by ext; simp [support,b]
  exact ⟨b,by rw [wt_card,he,hs]⟩

/-- The same matroid works for every fixed positive fractional threshold. The
code, shift and full matroid (not just the hard submatrix) precede that choice. -/
theorem family :
    ∃ (A : ∀ n : ℕ, System (24*n) (256*n)) (b : ∀ n : ℕ, Cube (256*n))
      (Q : ∀ n : ℕ, Realization (rhs (A n) (b n)) (eval (A n)) n),
      (∀ n, DualDistance (A n) n) ∧
      ∀ η₀ : ℝ, 0 < η₀ → η₀ ≤ 1/256 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ η : ℝ, η₀ ≤ η → η ≤ 1/256 →
        Requires (gap (Q n).M (centers (rhs (A n) (b n))) (256*n) η) (exp (c*(n:ℝ)^(1/7:ℝ))) := by
  have get (n : ℕ) : ∃ A : System (24*n) (256*n), DualDistance A n ∧
      ∀ x y, x ≠ y → 2*(n:ℝ) ≤ dist (eval A x) (eval A y) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · refine ⟨fun _ => ∅,?_,?_⟩
      · intro S hs hn; exact (hn (card_eq_zero.mp (by omega))).elim
      · intro x y _; simpa using (show 0 ≤ dist (eval (fun _ : Fin (256*0) => (∅ : Mask (24*0))) x)
          (eval (fun _ => ∅) y) from sum_nonneg fun _ _ => val_nn _)
    exact good_code n hn
  choose A hA hp using get
  choose b hb using fun n => take_shift (by omega : n ≤ 256*n)
  have build (n : ℕ) := shifted (hp n) (hb n) (by omega)
  let Q := fun n => Classical.choice (build n)
  refine ⟨A,b,Q,hA,fun η₀ hη₀ _ => ?_⟩
  obtain ⟨c,hc,h⟩ := separated_power (α := 1) (a := 0) one_pos hη₀ le_rfl (by norm_num)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ),absorb_one hc (by norm_num : (0:ℝ) < 1/7)] with n hn hn' hol
  intro η he hu
  apply (Q n).lp _ hol
  simpa using hn (η := η) (t := n) (by omega : 0 < 256*n) (by simp) (by simpa using he)
    (by linarith) ((hA n).translate (b n)) (hA n).uniform

/-- The maximization certificate with factor `α` corresponds to normalized
subtraction `1-α(1-1/256)`. This is positive precisely below `256/255`. -/
theorem max_margin {α : ℝ} (h : 1 ≤ α) (h' : α < 256/255) :
    0 < 1-α*(1-1/256) ∧ 1-α*(1-1/256) ≤ 1/256 := by constructor <;> linarith
end LPPCP.Bases
