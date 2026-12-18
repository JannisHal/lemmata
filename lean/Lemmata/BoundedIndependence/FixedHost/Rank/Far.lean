module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Regular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open Real (exp log)

/-! Counting far cosets and retaining every intermediate radius on one host. -/

variable {I V : Type} [Fintype I]

def wt (S : I → Finset V) (b : Cube I) (y : Cube V) : ℕ :=
  ∑ i, (b i ^^ parity (S i) y).toNat

def Distance (S : I → Finset V) (b : Cube I) (e : ℕ) : Prop :=
  (∀ y, e ≤ wt S b y) ∧ ∃ y, wt S b y = e

namespace Far

lemma onebit (u : ℝ) (c : Bool) :
    (∑ z : Bool, exp (u * (1-2*((z ^^ c).toNat:ℝ)))) = 2 * Real.cosh u := by
  rw [Fintype.sum_bool,Real.cosh_eq]
  cases c <;> norm_num <;> ring

def moment (u : ℝ) (S : I → Finset V) (b : Cube I) (y : Cube V) :=
  exp (u * (Fintype.card I - 2*(wt S b y:ℝ)))

variable [DecidableEq I]

lemma average (u : ℝ) (S : I → Finset V) (y : Cube V) :
    (∑ b, moment u S b y) ≤
      (2:ℝ)^Fintype.card I * exp (Fintype.card I * (u^2/2)) := by
  let f := fun (i : I) (z : Bool) => exp (u * (1-2*((z ^^ parity (S i) y).toNat:ℝ)))
  have he (b : Cube I) : moment u S b y = ∏ i, f i (b i) := by
    unfold f moment wt
    rw [← Real.exp_sum,← mul_sum,sum_sub_distrib,← mul_sum]
    simp
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  have hf (i : I) : ∑ z, f i z = 2 * Real.cosh u := onebit _ _
  simp only [hf,prod_const,card_univ,mul_pow,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos u).le
    (Real.cosh_le_exp_half_sq u) _) (by positivity)

lemma entropy {u : ℝ} {m q : ℕ} (h : (q:ℝ) < u^2*m) :
    (2:ℝ)^q * exp (m * (u^2/2)) < exp (2*u^2*m) := by
  have he : (2:ℝ)^q ≤ exp q := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp 1] : 2 ≤ exp 1) q
    rwa [← Real.exp_nat_mul,mul_one] at hh
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_lt_exp]
  linarith [Nat.cast_nonneg (α := ℝ) q]

variable [Fintype V] [DecidableEq V]

theorem exists_far (S : I → Finset V) {u : ℝ} (hu : 0 < u)
    (h : (Fintype.card V:ℝ) < u^2 * Fintype.card I) :
    ∃ b, ∀ y, (1/2 - u) * Fintype.card I < (wt S b y:ℝ) := by
  by_contra! hbad
  have he (b : Cube I) :
      exp (2*u^2*Fintype.card I) ≤ ∑ y, moment u S b y := by
    obtain ⟨y,hy⟩ := hbad b
    refine le_trans ?_ (single_le_sum (f := moment u S b) (fun _ _ => (Real.exp_pos _).le)
      (mem_univ y))
    rw [moment,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hy hu.le]
  have hh := sum_le_sum (s := univ) (fun b _ => he b)
  rw [sum_comm (f := fun b y => moment u S b y)] at hh
  have ht := hh.trans (sum_le_sum (s := univ) (fun y _ => average u S y))
  simp only [sum_const,card_univ,Cube,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at ht
  have hh' := mul_lt_mul_of_pos_left (entropy h) (by positivity : 0 < (2:ℝ)^Fintype.card I)
  linarith

end Far

def word (D : Finset I) [DecidableEq I] : Cube I := fun i => decide (i ∈ D)

lemma wt_shift (S : I → Finset V) (b : Cube I) (x y : Cube V) :
    wt S (translate S b x) y = wt S b (fun v => x v ^^ y v) := by
  simp only [wt,translate,evaluate,sum_xor,Bool.xor_assoc]

lemma valid {S : I → Finset V} {b : Cube I} {e : ℕ} (h : Distance S b e)
    [Nonempty I] {η : ℝ} (hη : η * Fintype.card I ≤ e) :
    ∀ x y, 0 ≤ crossSlack S b η x y := by
  intro x y
  have he : e ≤ crossWeight S b x y := h.1 (fun v => x v ^^ y v)
  exact sub_nonneg.mpr ((le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := I) :
    0 < (Fintype.card I:ℝ))).mpr (hη.trans (by exact_mod_cast he)))

variable [DecidableEq I]

lemma wt_word (S : I → Finset V) (D : Finset I) :
    wt S (word D) (fun _ => false) = D.card := by
  have he (i : I) : ((word D i ^^ parity (S i) (fun _ => false)).toNat) =
      if i ∈ D then 1 else 0 := by
    by_cases h : i ∈ D <;> simp [parity,word,h]
  simp only [wt,he,← card_filter]
  simp

/-- Deleting any subset of errors from a nearest word preserves its optimality. -/
lemma erase_errors (S : I → Finset V) (z : Cube I) (D : Finset I)
    (hD : D ⊆ univ.filter (fun i => z i = true))
    (h : ∀ y, wt S z (fun _ => false) ≤ wt S z y) :
    Distance S (word D) D.card := by
  refine ⟨?_,fun _ => false,wt_word S D⟩
  intro y
  rw [← wt_word S D]
  have hi : wt S z y + wt S (word D) (fun _ => false) ≤
      wt S z (fun _ => false) + wt S (word D) y := by
    unfold wt
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h' : i ∈ D
    · simp [word,h',(mem_filter.mp (hD h')).2,add_comm]
    · have hp : parity (S i) (fun _ => false) = false := by simp [parity]
      simp only [hp,word,decide_eq_false h']
      cases z i <;> cases parity (S i) y <;> decide
  specialize h y
  omega

variable [Fintype V] [DecidableEq V]

/-- One nearest error set whose entire powerset consists of nearest words. -/
theorem nearest_set (S : I → Finset V) (b : Cube I) :
    ∃ D : Finset I, Distance S b D.card ∧
      ∀ T ⊆ D, Distance S (word T) T.card := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ (wt S b) univ_nonempty
  let z := translate S b x
  let D := univ.filter (fun i => z i = true)
  have he : D.card = wt S b x := by
    unfold D wt
    rw [card_filter]
    refine sum_congr rfl ?_
    intro i _
    change (if z i = true then 1 else 0) = (z i).toNat
    cases z i <;> decide
  refine ⟨D,?_,?_⟩
  · rw [he]
    exact ⟨fun y => hx y (mem_univ _),x,rfl⟩
  · intro T hT
    apply erase_errors S z T hT
    intro y
    simp only [z,wt_shift,Bool.xor_false]
    exact hx _ (mem_univ _)

omit [Fintype V] [Fintype I] in
lemma independent_injective {S : I → Finset V} {t : ℕ} (h : IndependentTo S t)
    (ht : 2 ≤ t) : Function.Injective S := by
  intro i j he
  by_contra hn
  obtain ⟨v,hv⟩ := h {i,j} (by simp) (by simpa [hn])
  by_cases hm : v ∈ S j <;> simp [filter_insert,filter_singleton,he,hm,hn] at hv
  revert hv
  decide

end FixedHost.Rank
