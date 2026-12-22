module

public import Lemmata.TspBounds.Hamilton.Layer
public import Lemmata.TspBounds.Common.Chain

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Average over all wire patterns, layer shuffles and independent
orientation triples. A translated bit string preserves this expectation. -/
noncomputable section
namespace Hamilton
open Finset TspCount Row
open FixedHost.Rank (Cube)
open scoped BigOperators

abbrev Site (l n : ℕ) := Fin l × Fin n
abbrev Stack (l n : ℕ) := Fin l → Shuffle n
abbrev Path (l n : ℕ) := Fin (l+1) → Word n
abbrev Label (l n : ℕ) := Site l n → Bits
variable {l n : ℕ}

def input (ω : Stack l n) (x : Path l n) (i : Site l n) : Bits :=
  triples n (x i.1.castSucc ∘ ω i.1) i.2
def output (ω : Stack l n) (x : Path l n) (i : Site l n) : Bits :=
  triples n (x i.1.succ ∘ ω i.1) i.2

def score (ω : Stack l n) (r : Label l n) (x : Path l n) : ℕ :=
  ∑ i, price (plugs (r i) (input ω x i) (output ω x i))

def Z (ω : Stack l n) (r : Label l n) : ℝ := ∑ x, t ^ score ω r x

lemma nonneg (ω : Stack l n) (r : Label l n) : 0 ≤ Z ω r := by
  have := t_pos
  unfold Z
  positivity

lemma local_mean (ω : Stack l n) (x : Path l n) :
    (𝔼 r, t ^ score ω r x) =
    ∏ j : Fin l, batch (x j.castSucc ∘ ω j) (x j.succ ∘ ω j) := by
  let f (i : Site l n) (b : Bits) := t ^ price (plugs b (input ω x i) (output ω x i))
  have he (r : Label l n) : t ^ score ω r x = ∏ i, f i (r i) :=
    (prod_pow_eq_pow_sum _ _ _).symm
  simp_rw [he]
  rw [mean_prod f,Fintype.prod_prod_type]
  simp only [f,Fintype.expect_eq_sum_div_card,batch,mix,input,output]
  norm_num [Bits,Fintype.card_prod]

def K (x y : Word n) := 𝔼 σ : Shuffle n, batch (x ∘ σ) (y ∘ σ)

lemma K_nonneg (x y : Word n) : 0 ≤ K x y :=
  expect_nonneg fun _ _ => batch_nn _ _

lemma K_bound (x : Word n) : (∑ y, K x y * amp y) ≤ loss n * amp x := by
  simpa only [K,expect_mul,expect_sum_comm] using layer x

lemma one_amp (x : Word n) : 1 ≤ (2:ℝ)^(3*n) * amp x := by
  have h : mult x ≤ (2:ℝ)^(3*n) := by
    have hc : Fintype.card (Lane n) = 3*n := by simp [Lane,mul_comm]
    unfold mult
    rw [hc]
    exact_mod_cast Nat.choose_le_two_pow (3*n) (ones x)
  rw [amp,← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr (mult_pos x)),one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h.trans
    ((show (2:ℝ)^(3*n) ≤ 2^(3*n+3*n) from pow_le_pow_right₀ (by norm_num) (by omega)).trans_eq
      (by rw [pow_add,sq]))⟩

lemma sum_amp (n : ℕ) : (∑ x : Word n, amp x) ≤ (2:ℝ)^(3*n) := by
  have hu (x : Word n) : 1 ≤ mult x := by
    unfold mult
    exact_mod_cast (show 1 ≤ (Fintype.card (Lane n)).choose (ones x)
      from Nat.choose_pos (ones_le x))
  calc
    _ ≤ ∑ _x : Word n, (1:ℝ) := sum_le_sum fun x _ =>
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hu x))
    _ = _ := by simp [Word,Cube,Lane,mul_comm]

def estimate (l n : ℕ) := (2:ℝ)^(6*n) * loss n ^ l

theorem expectation (l n : ℕ) :
    (𝔼 ω : Stack l n, 𝔼 r, Z ω r) ≤ estimate l n := by
  have hw (x : Path l n) :
      (𝔼 ω : Stack l n, 𝔼 r, t ^ score ω r x) = seqWeight K x := by
    simp_rw [local_mean]
    exact mean_prod (fun j : Fin l => fun σ : Shuffle n => batch (x j.castSucc ∘ σ) (x j.succ ∘ σ))
  simp only [Z,expect_sum_comm,hw]
  refine (chain K_nonneg (by positivity) (loss_pos n).le one_amp K_bound l).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_amp n)
    (mul_nonneg (by positivity) (pow_nonneg (loss_pos n).le _))).trans_eq ?_
  unfold estimate
  rw [show 6*n = 3*n+3*n by omega,pow_add]
  ring

def twist (b : Bool) (a : Bits) : Bits := (a.1,a.2.1 ^^ b,a.2.2)

def translated (w : Cube (Site l n)) : Equiv.Perm (Label l n) :=
  Function.Involutive.toPerm (fun r i => twist (w i) (r i)) (by
    intro r; funext i; simp [twist])

lemma translate_mean (ω : Stack l n) (w : Cube (Site l n)) :
    (𝔼 r, Z ω (translated w r)) = 𝔼 r, Z ω r :=
  Fintype.expect_equiv (translated w) _ _ (fun _ => rfl)

theorem union_estimate {V : Type} [Fintype V] (w : Stack l n → V → Cube (Site l n)) :
    (𝔼 ω : Stack l n, 𝔼 r, ∑ v, Z ω (translated (w ω v) r)) ≤
    Fintype.card V * estimate l n := by
  simp only [expect_sum_comm,translate_mean,sum_const,nsmul_eq_mul,← mul_expect]
  exact mul_le_mul_of_nonneg_left (expectation l n) (by positivity)

end Hamilton
