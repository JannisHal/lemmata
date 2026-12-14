module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Spread
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
An independent finite proof of the moment estimate in Section 3 of
notes/branching-factor-polylog-loss.md. The tensorization here works
directly with even powers, without any unspecified degree constants.
-/

namespace BranchingMoment
open Finset BranchingSpread
noncomputable section

lemma diff_pow {u v : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) (q : ℕ) :
    u * (u^q - v^q) ≤ q*(u-v)*u^q := by
  have hu := hv.trans huv
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih hv,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (mul_nonneg (sq_nonneg (u-v)) (pow_nonneg hu q))]

lemma variance {u v Y : ℝ} (hv : 0 ≤ v) (huv : v ≤ u)
    (hy : 0 ≤ Y) (h : (u-v)^2 ≤ 16*Y*u) (q : ℕ) :
    (u-v)*(u^q-v^q) ≤ 16*q*Y*(u^q + v^q) := by
  have hu := hv.trans huv
  rcases eq_or_lt_of_le hu with he | he
  · have he' : v = u := by linarith
    subst v
    rw [sub_self, zero_mul]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith [mul_le_mul_of_nonneg_left (diff_pow hv huv q) (sub_nonneg.mpr huv),
    mul_le_mul_of_nonneg_right h (show 0 ≤ (q:ℝ)*u^q by positivity),
    show 0 ≤ 16*(q:ℝ)*Y*u*v^q by positivity]

lemma increment (x y : ℝ) (q : ℕ) :
    ((x+y)^2)^(q+1) + ((x-y)^2)^(q+1) ≤
       (x^2+(1+8*q)*y^2) * (((x+y)^2)^q + ((x-y)^2)^q) := by
  have hm : ((x+y)^2-(x-y)^2)^2 = 16*y^2*x^2 := by ring
  rw [pow_succ ((x+y)^2) q, pow_succ ((x-y)^2) q]
  rcases le_total ((x-y)^2) ((x+y)^2) with h | h
  · have hsq : x^2 ≤ (x+y)^2 := by linarith [sq_nonneg y]
    have hb := variance (sq_nonneg _) h (sq_nonneg y)
      (hm.le.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) q
    linarith
  · have hsq : x^2 ≤ (x-y)^2 := by linarith [sq_nonneg y]
    have hm' : ((x-y)^2-(x+y)^2)^2 = 16*y^2*x^2 := by ring
    have hb := variance (sq_nonneg _) h (sq_nonneg y)
      (hm'.le.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) q
    linarith

theorem two_point (x y : ℝ) (q : ℕ) :
    (1/2:ℝ)*((x-y)^2)^q + (1/2:ℝ)*((x+y)^2)^q ≤
        (x^2 + 8*q*y^2)^q := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have h1 : (x^2 + 8*q*y^2)^q ≤ (x^2+8*((q:ℝ)+1)*y^2)^q :=
      pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg y]) _
    have h2 : x^2 + (1+8*q)*y^2 ≤ x^2+8*((q:ℝ)+1)*y^2 := by linarith [sq_nonneg y]
    have h := mul_le_mul h2 (ih.trans h1) (by positivity) (by positivity)
    rw [Nat.cast_succ, pow_succ' (x^2+8*((q:ℝ)+1)*y^2)]
    linarith [increment x y q]

end
end BranchingMoment

namespace BranchingMoment
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G : Finset V}
variable {q : ℕ} {a b : ℝ} {f g : Finset V → ℝ}

lemma convex_power (ha : 0 < a) (hb : 0 < b) (q : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^q ≤ ((a+b)^q*(a/(a+b))/a^q)*x^q + ((a+b)^q*(b/(a+b))/b^q)*y^q := by
  have ht : 0 < a+b := by positivity
  have h := (convexOn_pow (𝕜 := ℝ) q).2
    (show x/a ∈ Set.Ici (0:ℝ) from show 0 ≤ x/a by positivity)
    (show y/b ∈ Set.Ici (0:ℝ) from show 0 ≤ y/b by positivity)
    (show 0 ≤ a/(a+b) by positivity) (show 0 ≤ b/(a+b) by positivity) (by field_simp)
  simp only [smul_eq_mul] at h
  rw [show a/(a+b)*(x/a) + b/(a+b)*(y/b) = (x+y)/(a+b) by field_simp,
    div_pow, div_pow, div_pow, div_le_iff₀ (by positivity)] at h
  exact h.trans (le_of_eq (by ring))

lemma ber_vanish (hq : 0 < q) (hf : ∀ W, 0 ≤ f W)
    (h : ber G (1/2) (fun W => f W ^ q) ≤ 0^q) :
    ∀ W ⊆ G, f W = 0 := by
  intro W hW
  rw [zero_pow hq.ne'] at h
  have hw : ∀ Y : Finset V, 0 < weight G (1/2) Y := by
    intro Y
    unfold weight
    exact mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have hw' : ∀ Y ∈ G.powerset, 0 ≤ weight G (1/2) Y * f Y ^ q :=
    fun Y _ => mul_nonneg (hw Y).le (pow_nonneg (hf Y) _)
  have hle := (single_le_sum hw' (mem_powerset.mpr hW)).trans h
  by_contra hne
  exact (mul_pos (hw W) (pow_pos (lt_of_le_of_ne (hf W) (Ne.symm hne)) q)).not_ge hle

lemma minkowski (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ W, 0 ≤ f W) (hg : ∀ W, 0 ≤ g W)
    (hfa : ber G (1/2) (fun W => f W ^ q) ≤ a^q)
    (hgb : ber G (1/2) (fun W => g W ^ q) ≤ b^q) :
    ber G (1/2) (fun W => (f W + g W)^q) ≤ (a+b)^q := by
  rcases eq_or_lt_of_le ha with ha0 | ha'
  · subst a
    rw [zero_add]
    refine le_trans (ber_mono (by norm_num) (by norm_num) ?_) hgb
    intro W hW
    rw [ber_vanish hq hf hfa W hW, zero_add]
  rcases eq_or_lt_of_le hb with hb0 | hb'
  · subst b
    rw [add_zero]
    refine le_trans (ber_mono (by norm_num) (by norm_num) ?_) hfa
    intro W hW
    rw [ber_vanish hq hg hgb W hW, add_zero]
  let ca := (a+b)^q*(a/(a+b))/a^q
  let cb := (a+b)^q*(b/(a+b))/b^q
  have hca : 0 ≤ ca := by unfold ca; positivity
  have hcb : 0 ≤ cb := by unfold cb; positivity
  have h := add_le_add (mul_le_mul_of_nonneg_left hfa hca)
    (mul_le_mul_of_nonneg_left hgb hcb)
  rw [← ber_lin] at h
  have hsum := (ber_mono (by norm_num) (by norm_num)
      (f := fun W => (f W + g W)^q)
      (fun W _ => convex_power ha' hb' q (hf W) (hg W))).trans h
  refine hsum.trans (le_of_eq ?_)
  unfold ca cb
  field_simp

end
end BranchingMoment

namespace BranchingMoment
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G : Finset V} {q : ℕ}

def sign (v : V) (W : Finset V) : ℝ := if v ∈ W then 1 else -1

def chi (J W : Finset V) := ∏ i ∈ J, sign i W

def poly (G : Finset V) (a : Finset V → ℝ) (W : Finset V) :=
    ∑ J ∈ G.powerset, a J * chi J W

def energy (G : Finset V) (q : ℕ) (a : Finset V → ℝ) :=
    ∑ J ∈ G.powerset, (8*(q:ℝ))^J.card * (a J)^2

omit [DecidableEq V] in
lemma energy_nn (G : Finset V) (q : ℕ) (a : Finset V → ℝ) : 0 ≤ energy G q a :=
  sum_nonneg (fun _ _ => by positivity)

lemma energy_insert {v : V} (hv : v ∉ G) (q : ℕ) (a : Finset V → ℝ) :
    energy (insert v G) q a =
      energy G q a + (8*q) * energy G q (fun J => a (insert v J)) := by
  unfold energy
  rw [sum_powerset_insert hv, mul_sum]
  congr 1
  apply sum_congr rfl
  intro J hJ
  rw [card_insert_of_notMem (fun h => hv (mem_powerset.mp hJ h)), pow_succ]
  ring

lemma poly_insert {v : V} (hv : v ∉ G) (a : Finset V → ℝ) (W : Finset V) :
    poly (insert v G) a W = poly G a W +
      sign v W * poly G (fun J => a (insert v J)) W := by
  unfold poly
  rw [sum_powerset_insert hv, mul_sum]
  congr 1
  apply sum_congr rfl
  intro J hJ
  unfold chi
  rw [prod_insert (fun h => hv (mem_powerset.mp hJ h))]
  ring

lemma poly_fresh {v : V} (hv : v ∉ G) (a : Finset V → ℝ) (W : Finset V) :
    poly G a (insert v W) = poly G a W := by
  apply sum_congr rfl
  intro J hJ
  apply congrArg (fun z => a J * z)
  apply prod_congr rfl
  intro i hi
  have hn : i ≠ v := fun he => hv (he ▸ mem_powerset.mp hJ hi)
  simp [sign, hn]

theorem moment (G : Finset V) (hq : 0 < q) (a : Finset V → ℝ) :
    ber G (1/2) (fun W => ((poly G a W)^2)^q) ≤ (energy G q a)^q := by
  induction G using Finset.induction_on generalizing a with
  | empty => simp [ber, weight, poly, chi, energy]
  | @insert v G hv ih =>
    let b := fun J : Finset V => a (insert v J)
    have h := ih b
    have hb : ber G (1/2) (fun W => (8*q*(poly G b W)^2)^q) ≤ (8*q*energy G q b)^q := by
      simp_rw [mul_pow (8*(q:ℝ)), ber_scale]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hsum := minkowski hq (energy_nn G q a) (mul_nonneg (by positivity) (energy_nn G q b))
      (fun W => sq_nonneg (poly G a W)) (fun W => mul_nonneg (by positivity) (sq_nonneg (poly G b W)))
      (ih a) hb
    rw [energy_insert hv, ber_insert hv, ← ber_lin]
    refine le_trans (ber_mono (by norm_num) (by norm_num) ?_) hsum
    intro W hW
    have hn : v ∉ W := fun h => hv (hW h)
    rw [poly_insert hv, poly_insert hv, poly_fresh hv, poly_fresh hv,
      show sign v W = -1 by simp [sign, hn],
      show sign v (insert v W) = 1 by simp [sign],
      neg_one_mul, one_mul, ← sub_eq_add_neg, show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact two_point _ _ q

end
end BranchingMoment

namespace BranchingMoment
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G : Finset V} {q : ℕ}

def fourier (G : Finset V) (f : Finset V → ℝ) (J : Finset V) :=
  ber G (1/2) (fun W => f W * chi J W)

def rho (q : ℕ) : ℝ := 1/(8*q)

def smoothed (G : Finset V) (q : ℕ) (f : Finset V → ℝ) (J : Finset V) :=
  (rho q)^J.card * fourier G f J

def squareMass (G : Finset V) (q : ℕ) (f : Finset V → ℝ) :=
  ∑ J ∈ G.powerset, (rho q)^J.card * (fourier G f J)^2

lemma smoothed_energy (G : Finset V) (hq : 0 < q) (f : Finset V → ℝ) :
    energy G q (smoothed G q f) = squareMass G q f := by
  unfold energy squareMass
  apply sum_congr rfl
  intro J _
  unfold smoothed rho
  rw [one_div_pow]
  field_simp

lemma smoothed_pairing (G : Finset V) (q : ℕ) (f : Finset V → ℝ) :
    ber G (1/2) (fun W => f W * poly G (smoothed G q f) W) = squareMass G q f := by
  unfold poly
  simp_rw [mul_sum]
  rw [ber_sum (f := fun J W => f W * (smoothed G q f J * chi J W))]
  apply sum_congr rfl
  intro J _
  rw [show (fun W => f W * (smoothed G q f J * chi J W)) =
       (fun W => smoothed G q f J * (f W * chi J W)) by funext; ring,
    ber_scale]
  unfold smoothed fourier
  ring

lemma tail {x R v : ℝ} (hR : 0 < R) (hq : 0 < q) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v*x ≤ R*v + (R/(R^2)^q)*(x^2)^q := by
  rcases le_total x R with h | h
  · linarith [mul_le_mul_of_nonneg_left h hv, show 0 ≤ R / (R^2)^q * (x^2)^q by positivity]
  have hx := hR.trans_le h
  have hs : x ≤ R/(R^2)^q * (x^2)^q := by
    rw [← pow_mul, ← pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*q ≠ 0 by omega)
    rw [hj, pow_succ R j, pow_succ x j]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h j) (show 0 ≤ R*x by positivity)]
  linarith [mul_nonneg hR.le hv, mul_le_mul_of_nonneg_right hv' hx.le]

theorem weighted_fourier (G : Finset V) (hq : 0 < q)
    (f : Finset V → ℝ) (hf : ∀ W, 0 ≤ f W) (hf' : ∀ W, f W ≤ 1)
    (hlarge : (1/4:ℝ)^q ≤ ber G (1/2) f) :
    squareMass G q f ≤ 16*(ber G (1/2) f)^2 := by
  let s := squareMass G q f
  have hs0 : 0 ≤ s := by
    unfold s
    rw [← smoothed_energy G hq]
    exact energy_nn _ _ _
  rcases eq_or_lt_of_le hs0 with he | hs
  · change s ≤ _
    rw [← he]
    positivity
  let R := 2*Real.sqrt s
  have hR : 0 < R := by unfold R; positivity
  let P := poly G (smoothed G q f)
  have hpoly : ber G (1/2) (fun W => ((P W)^2)^q) ≤ s^q := by
    simpa only [P,s,smoothed_energy G hq] using moment G hq (smoothed G q f)
  have hpoint := ber_mono (G := G) (p := 1/2) (by norm_num) (by norm_num)
    (f := fun W => f W * P W) (fun W _ => tail hR hq (hf W) (hf' W))
  rw [ber_lin, smoothed_pairing] at hpoint
  have haux : (R/(R^2)^q)*s^q = R*(1/4:ℝ)^q := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    have hsR : R^2 = 4*s := by unfold R; rw [mul_pow, Real.sq_sqrt hs.le]; ring
    rw [hsR, show s/(4*s) = 1/4 by field_simp]
  have hup : s ≤ R * ber G (1/2) f + R * (1/4:ℝ)^q := by
    rw [← haux]
    exact hpoint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpoly (by positivity)))
  have hsqrt : Real.sqrt s ≤ 4 * ber G (1/2) f := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hs)
    rw [← sq, Real.sq_sqrt hs.le]
    unfold R at hup
    linarith [mul_le_mul_of_nonneg_left hlarge (Real.sqrt_nonneg s)]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg s) hsqrt 2
  rw [Real.sq_sqrt hs.le] at hsq
  change s ≤ _
  linarith

end
end BranchingMoment

end Lemmata.SpanningTreeXcLowerBound
