module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Walsh
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

/-!
Weighted energy of the multilinear derivatives. Under iteration, the weights
compose by (a,u) and (b,v) going to (ab,u+a²v). Setting u=1−a²
recovers the conditional second moment. These identities are exact for
arbitrary real weights, even those exceeding the conditional variance.
-/
def bil (a u : ℝ) (f g : Field I) (x : Cube I) : ℝ :=
  ∑ U, u^U.card * (partialNoise a U f x * partialNoise a U g x)

def energy (a u : ℝ) (f : Field I) := bil a u f f

lemma pow_terms (S T : Finset I) (h : Finset I → ℝ) (c u : ℝ)
    (hh : ∀ U, U ⊆ S → U ⊆ T → h U = c^((S ∩ T) \ U).card) :
    (∑ U : Finset I, if U ⊆ S ∧ U ⊆ T then u^U.card * h U else 0) =
      (u+c)^(S∩T).card := by
  rw [← sum_filter]
  have hf : (univ.filter fun U => U ⊆ S ∧ U ⊆ T) = (S∩T).powerset := by
    ext U
    simp [subset_inter_iff]
  rw [hf]
  have hp := prod_add (fun _ => u) (fun _ => c) (S∩T)
  simp only [prod_const] at hp
  rw [hp]
  refine sum_congr rfl ?_
  intro U hU
  obtain ⟨hs,ht⟩ := subset_inter_iff.mp (mem_powerset.mp hU)
  rw [hh U hs ht]

omit [Fintype I] in
lemma cut_diff {S T U : Finset I} (hs : U ⊆ S) (ht : U ⊆ T) :
    (S\U) ∆ (T\U) = S ∆ T := by
  ext i
  simp only [mem_symmDiff,mem_sdiff]
  have h1 := @hs i
  have h2 := @ht i
  tauto

omit [Fintype I] in
lemma cut_meet (S T U : Finset I) :
    (S\U) ∩ (T\U) = (S∩T)\U := by
  ext i
  simp only [mem_inter,mem_sdiff]
  tauto

omit [Fintype I] in
lemma cut_exp {S T U : Finset I} (hs : U ⊆ S) (ht : U ⊆ T) :
    (S\U).card + (T\U).card = (S∆T).card + 2*((S∩T)\U).card := by
  have h1 := card_union_add_card_inter S T
  have hc : S ∪ T = (S ∆ T) ∪ (S ∩ T) := by
    ext i
    simp only [mem_union,mem_inter,mem_symmDiff]
    tauto
  have hd : Disjoint (S∆T) (S∩T) := by
    rw [disjoint_left]
    intro i hi ht'
    simp only [mem_symmDiff,mem_inter] at hi ht'
    tauto
  rw [hc,card_union_of_disjoint hd] at h1
  have h2 := subset_inter hs ht
  rw [card_sdiff_of_subset hs,card_sdiff_of_subset ht,card_sdiff_of_subset h2]
  have := card_le_card h2
  have := card_le_card hs
  have := card_le_card ht
  omega

def liftBil (a u : ℝ) (B : Field I → Field I → Field I)
    (f g : Field I) (x : Cube I) : ℝ :=
  ∑ U, u^U.card * B (partialNoise a U f) (partialNoise a U g) x

def onChars (b w : ℝ) (B : Field I → Field I → Field I) : Prop :=
  ∀ c d S T x, B (fun y => c*chi S y) (fun y => d*chi T y) x =
    (c*d) * ((w^((S∩T).card) * b^(S∆T).card) * chi (S∆T) x)

omit [Fintype I] in
lemma singleton_shape : onChars (I := I) 1 1 (fun f g x => f x * g x) := by
  intro c d S T x
  dsimp only
  rw [mul_mul_mul_comm,chi_diff]
  simp

lemma lift_shape (a u b w : ℝ) (B : Field I → Field I → Field I) (hb : onChars b w B) :
    onChars (a*b) (u+a^2*w) (liftBil a u B) := by
  intro c d S T x
  have h (U S : Finset I) (c : ℝ) :
      partialNoise a U (fun y => c*chi S y) =
        fun y => (if U ⊆ S then c * a^(S\U).card else 0)*chi (S\U) y := by
    funext y
    simp only [partial_mul,partial_char]
    split <;> ring
  unfold liftBil
  unfold onChars at hb
  simp only [h,hb]
  have hp := pow_terms S T (fun U => (a^2*w)^((S∩T)\U).card) (a^2*w) u
    (by intros; rfl)
  rw [← hp,sum_mul,sum_mul,mul_sum]
  refine sum_congr rfl ?_
  intro U _
  by_cases hs : U ⊆ S
  · by_cases ht : U ⊆ T
    · simp only [hs,ht,ite_true,and_self,cut_diff hs ht,cut_meet,mul_pow,← pow_mul]
      have hpow : a^(S\U).card * a^(T\U).card =
          a^(S∆T).card * a^(2*((S∩T)\U).card) := by
        rw [← pow_add,cut_exp hs ht,pow_add]
      linear_combination u^U.card*c*d*w^((S∩T)\U).card*b^(S∆T).card*chi (S∆T) x * hpow
    · simp [ht]
  · simp [hs]

lemma bil_shape (a u : ℝ) : onChars (I := I) a (u+a^2) (bil a u) := by
  have h := lift_shape a u 1 1 _ (singleton_shape (I := I))
  rw [mul_one,mul_one] at h
  exact h

def onSums (B : Field I → Field I → Field I) : Prop :=
  ∀ (f g : Finset I → Field I) x,
    B (fun y => ∑ i, f i y) (fun y => ∑ j, g j y) x = ∑ i, ∑ j, B (f i) (g j) x

lemma lift_sums (a u : ℝ) (B : Field I → Field I → Field I) (hb : onSums B) :
    onSums (liftBil a u B) := by
  intro f g x
  unfold onSums at hb
  simp only [liftBil,partial_sum,hb,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma bil_sums (a u : ℝ) : onSums (I := I) (bil a u) := by
  apply lift_sums a u (fun f g x => f x * g x)
  intro f g x
  simp only [sum_mul,mul_sum]
  exact sum_comm

lemma by_chars {B C : Field I → Field I → Field I} {b w : ℝ}
    (bs : onSums B) (cs : onSums C) (bh : onChars b w B) (ch : onChars b w C) : B = C := by
  funext f g x
  let m := fun (f : Field I) (S : Finset I) (y : Cube I) => coeff id f S * chi S y
  have he (f : Field I) : f = fun y => ∑ S, m f S y := (funext (expansion f)).symm
  rw [he f,he g,bs,cs]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    (bh _ _ _ _ _).trans (ch _ _ _ _ _).symm

lemma bil_nested (a u b v : ℝ) (f g : Field I) (x : Cube I) :
    (∑ U, u^U.card * bil b v (partialNoise a U f) (partialNoise a U g) x) =
    bil (a*b) (u+a^2*v) f g x := by
  have h := lift_shape a u _ _ _ (bil_shape (I := I) b v)
  rw [show u+a^2*(v+b^2) = u+a^2*v+(a*b)^2 by ring] at h
  exact congrFun (congrFun (congrFun (by_chars (lift_sums a u _ (bil_sums b v))
    (bil_sums _ _) h (bil_shape _ _)) f) g) x

lemma energy_nested (a u b v : ℝ) (f : Field I) (x : Cube I) :
    (∑ U, u^U.card * energy b v (partialNoise a U f) x) =
    energy (a*b) (u+a^2*v) f x :=
  bil_nested a u b v f f x

lemma noise_char (a : ℝ) (S : Finset I) (x : Cube I) :
    noise a (chi S) x = a^S.card * chi S x := by
  simp only [← partial_empty,partial_char,empty_subset,ite_true,sdiff_empty]

lemma bil_eq_noise (a : ℝ) (f g : Field I) :
    bil a (1-a^2) f g = noise a (fun x => f x*g x) := by
  let B := fun f g : Field I => noise a (fun x => f x * g x)
  have bs : onSums B := by
    intro l r x
    simp only [B,sum_mul,mul_sum,noise_sum]
    exact sum_comm
  have bc : onChars a 1 B := by
    intro c d S T x
    have he (y) : c * chi S y * (d * chi T y) = (c*d) * chi (S∆T) y := by
      rw [mul_mul_mul_comm,chi_diff]
    have h : noise a (fun y => c*d * chi (S∆T) y) x = _ :=
      congrFun (noise_mul a (c*d) (chi (S∆T))) x
    simp only [B,he,h,noise_char,one_pow,one_mul]
  have hh := bil_shape (I := I) a (1-a^2)
  rw [sub_add_cancel] at hh
  exact congrFun (congrFun (by_chars (bil_sums _ _) bs hh bc) f) g

lemma energy_noise (a : ℝ) (f : Field I) :
    energy a (1-a^2) f = noise a (fun x => f x ^ 2) := by
  rw [energy,bil_eq_noise]
  simp only [sq]

lemma energy_sum (a u : ℝ) (f : Field I) (x : Cube I) :
    energy a u f x = ∑ U, u^U.card * partialNoise a U f x ^ 2 := by
  simp only [energy,bil,sq]

lemma energy_mul (a u c : ℝ) (f : Field I) (x : Cube I) :
    energy a u (fun y => c * f y) x = c^2 * energy a u f x := by
  simp only [energy_sum,partial_mul,mul_pow,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma energy_mono (a : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (f : Field I) (x : Cube I) : energy a u f x ≤ energy a v f x := by
  rw [energy_sum,energy_sum]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hu hv _) (sq_nonneg _)

lemma energy_zero (a : ℝ) (f : Field I) (x : Cube I) :
    energy a 0 f x = noise a f x ^ 2 := by
  rw [energy_sum,sum_eq_single ∅]
  · simp [partial_empty]
  · intro U _ hu
    rw [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hu)),zero_mul]
  · simp

lemma energy_nn (a : ℝ) {u : ℝ} (hu : 0 ≤ u) (f : Field I) (x : Cube I) :
    0 ≤ energy a u f x := by
  rw [energy_sum]
  exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hu _) (sq_nonneg _)

lemma noise_nn {a : ℝ} (ha : a^2 ≤ 1) {f : Field I} (hf : ∀ x, 0 ≤ f x)
    (x : Cube I) : 0 ≤ noise a f x := by
  have hh := energy_nn a (sub_nonneg.mpr ha) (fun y => Real.sqrt (f y)) x
  simpa only [energy_noise,Real.sq_sqrt (hf _)] using hh

lemma noise_mono {a : ℝ} (ha : a^2 ≤ 1) {f g : Field I} (h : ∀ x, f x ≤ g x)
    (x : Cube I) : noise a f x ≤ noise a g x := by
  have hh := noise_nn ha (f := fun y => g y - f y) (fun y => sub_nonneg.mpr (h y)) x
  simpa only [noise_sub,sub_nonneg] using hh

lemma noise_const (a c : ℝ) (x : Cube I) : noise a (fun _ => c) x = c := by
  have h := congrFun (noise_mul a c (chi (∅ : Finset I))) x
  rw [show chi (∅ : Finset I) = fun _ => 1 by ext; simp] at h
  have he := noise_char a ∅ x
  rw [show chi (∅ : Finset I) = fun _ => 1 by ext; simp] at he
  simpa using h.trans (congrArg (c * ·) he)

lemma mean_noise (a : ℝ) (f : Field I) : (𝔼 x, noise a f x) = 𝔼 x, f x := by
  have h : coeff id (noise a f) ∅ = damp a (coeff id f) ∅ :=
    (cube_uniform (2 * Fintype.card I)).coeff_poly le_rfl _ low_of_mem
  simpa [coeff,dot,damp] using h

lemma sq_noise {a : ℝ} (ha : a^2 ≤ 1) (f : Field I) (x : Cube I) :
    (noise a f x)^2 ≤ noise a (fun y => f y^2) x := by
  rw [← energy_zero,← energy_noise]
  exact energy_mono a le_rfl (sub_nonneg.mpr ha) f x

lemma square_noise {a : ℝ} (ha : a^2 ≤ 1) (f : Field I) :
    square (noise a f) ≤ square f := by
  unfold square
  rw [← mean_noise a (fun x => f x ^ 2)]
  exact expect_le_expect fun x _ => sq_noise ha f x

end FixedHost.Rank
