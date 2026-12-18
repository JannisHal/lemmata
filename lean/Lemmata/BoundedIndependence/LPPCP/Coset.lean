module

public import Lemmata.BoundedIndependence.LPPCP.Witness
public import Lemmata.BoundedIndependence.LPPCP.Formulation

/-! Sections 4–5: the deterministic single-coset construction. Matrix rows are masks;
every column of the slack matrix is indexed by an assignment, not by an image word. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {n m t D : ℕ} {η θ L : ℝ}

def xor (x y : Cube m) : Cube m := fun i => x i ^^ y i

def zeroWord (m : ℕ) : Cube m := fun _ => false

@[simp] lemma xor_zero (x : Cube m) : xor x (zeroWord m) = x := by ext; simp [xor, zeroWord]
@[simp] lemma zero_xor (x : Cube m) : xor (zeroWord m) x = x := by ext; simp [xor, zeroWord]
@[simp] lemma xor_cancel (x y : Cube m) : xor x (xor x y) = y := by
  ext; simp [xor]
lemma xor_assoc (x y z : Cube m) : xor (xor x y) z = xor x (xor y z) := by
  ext; simp [xor]

lemma chi_xor (S : Mask m) (x y : Cube m) : chi S (xor x y) = chi S x * chi S y := by
  simp [chi, xor, prod_mul_distrib]

lemma bit_inj : Function.Injective bit := by
  intro a b; cases a <;> cases b <;> norm_num [bit]

def parity (S : Mask m) (x : Cube m) : Bool := decide (chi S x = -1)

@[simp] lemma bit_parity (S : Mask m) (x : Cube m) : bit (parity S x) = chi S x := by
  have h : chi S x = 1 ∨ chi S x = -1 := by
    have he := chi_mul S S x
    simp at he
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases h with h|h <;> norm_num [bit, parity, h]

@[simp] lemma parity_empty (x : Cube m) : parity ∅ x = false := by norm_num [parity]
lemma parity_xor (S : Mask m) (x y : Cube m) :
    parity S (xor x y) = (parity S x ^^ parity S y) := by
  apply bit_inj; simp [chi_xor]

lemma parity_insert {i : Fin m} {S : Mask m} (hi : i ∉ S) (x : Cube m) :
    parity (insert i S) x = (x i ^^ parity S x) := by
  apply bit_inj; simp [chi, prod_insert hi]

abbrev System (n m : ℕ) := Fin m → Mask n

def eval (A : System n m) (y : Cube n) : Cube m := fun i => parity (A i) y
@[simp] lemma eval_xor (A : System n m) (x y : Cube n) :
    eval A (xor x y) = xor (eval A x) (eval A y) := by ext; simp [eval, xor, parity_xor]
@[simp] lemma eval_zero (A : System n m) : eval A (zeroWord n) = zeroWord m := by
  ext i; apply bit_inj; rw [eval, bit_parity]; simp [zeroWord, chi, bit]

/-- No nonempty set of at most `t` checks sums to the zero linear form over F₂. -/
def DualDistance (A : System n m) (t : ℕ) : Prop :=
  ∀ S : Mask m, S.card ≤ t → S ≠ ∅ → ∃ z : Cube n, parity S (eval A z) = true

structure Regular3Xor (A : System n m) (degree : ℕ) : Prop where
  arity : ∀ i, (A i).card = 3
  occurrence : ∀ j, (univ.filter fun i => j ∈ A i).card = degree
  distinct : Function.Injective A

variable {A : System n m} {b : Cube m}

def rhs (A : System n m) (b : Cube m) (x : Cube n) := xor b (eval A x)

lemma DualDistance.uniform (hA : DualDistance A t) : UniformTo (U n) (eval A) t := by
  intro S hs hn
  obtain ⟨z,hz⟩ := hA S hs hn
  have hχ : chi S (eval A z) = -1 := by rw [← bit_parity, hz]; rfl
  let e : Cube n ≃ Cube n := ⟨xor z, xor z, xor_cancel z, xor_cancel z⟩
  let f := fun x => chi S (eval A x)
  have he : (U n).avg (fun x => f (xor z x)) = (U n).avg f :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  simp only [f, eval_xor, chi_xor, hχ, Law.smul] at he
  linarith

lemma DualDistance.translate (hA : DualDistance A t) (b : Cube m) :
    UniformTo (U n) (rhs A b) t := by
  intro S hs hn; simp only [rhs, chi_xor, Law.smul, hA.uniform S hs hn, mul_zero]

def wt (z : Cube m) : ℝ := ∑ i, val (z i)
lemma dist_wt (x y : Cube m) : dist x y = wt (xor x y) := rfl
lemma dist_coset (A : System n m) (b : Cube m) (x y : Cube n) :
    dist (rhs A b x) (eval A y) = wt (rhs A b (xor x y)) := by
  rw [dist_wt]; simp only [rhs, eval_xor, xor_assoc]

lemma dist_triangle (x y z : Cube m) : dist x z ≤ dist x y + dist y z := by
  unfold dist; rw [← sum_add_distrib]
  apply sum_le_sum; intro i _; cases x i <;> cases y i <;> cases z i <;> norm_num [val]

lemma dist_self (x : Cube m) : dist x x = 0 := by simp [dist, val]

/-- Minimum over all assignments, expressed by a lower bound and an attaining word. -/
def Minimum (A : System n m) (b : Cube m) (d : ℝ) : Prop :=
  (∀ z, d ≤ wt (rhs A b z)) ∧ ∃ z, wt (rhs A b z) = d

lemma Minimum.translate {d : ℝ} (hd : Minimum A b d) (x : Cube n) : Minimum A (rhs A b x) d := by
  have he (z) : rhs A (rhs A b x) z = rhs A b (xor x z) := by simp [rhs, xor_assoc]
  obtain ⟨z,hz⟩ := hd.2
  exact ⟨fun y => by rw [he]; exact hd.1 _, xor x z, by rw [he, xor_cancel, hz]⟩

def support (z : Cube m) : Mask m := univ.filter (fun i => z i = true)
lemma wt_card (z : Cube m) : wt z = (support z).card := by simp [wt, support, val]

/-- Every intermediate distance is realized on the very same system. -/
theorem Minimum.trim {d : ℝ} (hd : Minimum A b d) (k : ℕ) (hk : k ≤ d) :
    ∃ b' : Cube m, Minimum A b' k ∧ wt b' = k := by
  obtain ⟨z,hz⟩ := hd.2
  let w := rhs A b z
  have hcard : k ≤ (support w).card := by
    have he : ((support w).card:ℝ) = d := (wt_card w).symm.trans hz
    exact_mod_cast hk.trans_eq he.symm
  obtain ⟨S,hS,hk'⟩ := exists_subset_card_eq hcard
  let b' := fun i => decide (i ∈ S)
  have he : support b' = S := by ext; simp [support, b']
  have hw : wt b' = k := by rw [wt_card, he, hk']
  have he' : dist w b' + wt b' = wt w := by
    unfold wt dist; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases hi : i ∈ S
    · have hwi := (mem_filter.mp (hS hi)).2; simp [b', hi, hwi, val]
    · simp [b', hi, val]
  refine ⟨b', ⟨?_, zeroWord n, by simp [rhs, hw]⟩, hw⟩
  intro x
  have hl := (hd.translate z).1 x
  change d ≤ dist w (eval A x) at hl
  change (k:ℝ) ≤ dist b' (eval A x)
  change wt w = d at hz
  linarith [dist_triangle w b' (eval A x)]

/-- The normalized shifted distance on a single coset. -/
def cosetSlack (A : System n m) (b : Cube m) (η : ℝ) (x y : Cube n) :=
  wt (rhs A b (xor x y)) / m - η

theorem coset_rank (hA : DualDistance A t) (ht : 4*D ≤ t) (hD : 1 ≤ D) (hm : 0 < m)
    (hη : 0 < η) (hη' : η ≤ 1) (hθ : θ^2 = 1-η) (hL : 0 ≤ L)
    (hs : SquareApprox m D θ (exp (-(2*L)))) (b : Cube m) :
    RankLB (cosetSlack A b η) (η / 8 * exp (L * (η/4))) := by
  have he : cosetSlack A b η = slack (rhs A b) (eval A) η := by
    funext x y; simp [cosetSlack, slack, dist_coset]
  rw [he]; exact separated (hA.translate b) hA.uniform ht hD hm hη hη' hθ hL hs

lemma raw_rank {s B : ℝ} (hm : 0 < m) (hr : RankLB (cosetSlack A b (s/m)) B) :
    RankLB (fun x y => wt (rhs A b (xor x y)) - s) B := by
  intro r h
  have he : cosetSlack A b (s/m) = fun x y => (m:ℝ)⁻¹ * (wt (rhs A b (xor x y)) - s) := by
    funext x y; unfold cosetSlack; rw [← sub_div, div_eq_inv_mul]
  apply hr; rw [he]; exact h.scale (by positivity)

/-- Ordinary rank at most m+1, in signed outer-product form. -/
theorem signed_factorization (A : System n m) (b : Cube m) (η : ℝ) (hm : 0 < m) :
    ∃ f g : Option (Fin m) → Cube n → ℝ, ∀ x y, cosetSlack A b η x y = ∑ i, f i x * g i y := by
  refine ⟨fun i x => Option.elim i (1/2-η) (fun j => -(2*(m:ℝ))⁻¹ * chi {j} (rhs A b x)),
    fun i y => Option.elim i 1 (fun j => chi {j} (eval A y)), ?_⟩
  intro x y
  have he := slack_eq (η := η) (u := rhs A b) (v := eval A) hm x y
  rw [slack, dist_coset] at he
  rw [cosetSlack, he, Fintype.sum_option]
  simp [Option.elim, mul_assoc, ← mul_sum, sub_eq_add_neg]

/-- The two-copy selector contains the single-coset matrix as a column restriction. -/
lemma selector_rank {B : ℝ} (h : RankLB (cosetSlack A b η) B) :
    RankLB (fun (x : Cube n) (z : Fin n → Bool → Bool) => wt (rhs A b (fun i => z i (x i))) / m - η) B := by
  intro r hr
  exact h r (hr.restrict id (fun (y : Cube n) i a => a ^^ y i))

end LPPCP
