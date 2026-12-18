module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Tree
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

/-!
In the scalar case we can simply keep a vector's direction while
adjusting the length. One extra coordinate permits mass zero at
some cube points. Only the pointwise error is needed to do this.
-/
lemma radial {m s δ γ : ℝ} (hm : 0 ≤ m) (hs : m ≤ s) (_hδ : 0 ≤ δ)
    (hg : 0 ≤ γ) (he : s-m ≤ δ*s+γ) : (√s - √m)^2 ≤ δ^2*s + 2*γ := by
  have hs0 := hm.trans hs
  have hx := Real.sqrt_le_sqrt hs
  have h1 := Real.sq_sqrt hm
  have h2 := Real.sq_sqrt hs0
  have h3 := Real.sqrt_nonneg m
  have h4 := Real.sqrt_nonneg s
  have hh : (√s-√m)^2 ≤ δ*√s*(√s-√m)+γ := by
    rcases eq_or_lt_of_le h4 with hz|hz
    · nlinarith
    apply le_of_mul_le_mul_left _ hz
    have hc : √s * (√s-√m) ≤ δ*s+γ := by nlinarith [mul_nonneg h3 (sub_nonneg.mpr hx)]
    have hd := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx)
    rw [← h2,Real.sqrt_sq h4] at hd
    nlinarith only [hd,mul_nonneg hg h3]
  rw [← h2,Real.sqrt_sq h4]
  nlinarith only [hh,sq_nonneg (δ*√s-(√s-√m))]

lemma radius {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    ∃ g : J → ℝ, (∑ j, g j ^ 2) = s ∧
      (∑ j, (g j - f j)^2) = (√s - √(∑ j, f j ^ 2))^2 := by
  classical
  let m := ∑ j, f j ^ 2
  have hm : 0 ≤ m := sum_nonneg fun _ _ => sq_nonneg _
  rcases hm.eq_or_lt with hz|hp
  · have hf (j : J) : f j = 0 := by
      have hh : f j ^ 2 ≤ m := single_le_sum (f := fun i => f i ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ j)
      nlinarith
    let j₀ := Classical.arbitrary J
    refine ⟨fun j => if j = j₀ then √s else 0,?_,?_⟩ <;>
      simp [ite_pow,hf,Real.sq_sqrt hs]
  · have hr := Real.sqrt_pos.mpr hp
    refine ⟨fun j => (√s/√m)*f j,?_,?_⟩
    · simp only [mul_pow,← mul_sum]
      change (√s/√m)^2 * m = _
      rw [div_pow,Real.sq_sqrt hs,Real.sq_sqrt hm,div_mul_cancel₀ _ hp.ne']
    · have he (j) : √s/√m*f j - f j = (√s/√m-1)*f j := by ring
      simp only [he,mul_pow,← mul_sum]
      change (√s/√m-1)^2 * m = (√s-√m)^2
      calc
        _ = (√s/√m-1)^2 * (√m)^2 := by rw [Real.sq_sqrt hm]
        _ = _ := by rw [← mul_pow,sub_mul,div_mul_cancel₀ _ hr.ne',one_mul]

namespace Frame

abbrev pad (F : Frame I) := F.join (single (fun _ => 0))

omit [DecidableEq I] [Fintype I] in
lemma pad_nonempty (F : Frame I) : Nonempty F.pad.J := ⟨Sum.inr ()⟩

omit [DecidableEq I] [Fintype I] in
lemma pad_mass (F : Frame I) : F.pad.mass = F.mass := by
  funext x
  simp [pad]

lemma pad_tail (F : Frame I) {a : ℝ} (ha : a^2 ≤ 1) (L : ℝ) (x : Cube I) :
    F.pad.tail a L x = F.tail a L x := by
  let k := fun f : Field I => ∑ U : Finset I,
      if (U.card : ℝ) ≤ L then 0 else (1-a^2)^U.card * partialNoise a U f x ^ 2
  have hz : k (fun _ => 0) = 0 := by simp [k,partialNoise,coeff,dot]
  rw [tail_sum F.pad _ _ ha,tail_sum F _ _ ha]
  change (∑ j : F.J ⊕ Unit, k (Sum.elim F.val (fun _ => fun _ => 0) j)) =
    ∑ j, k (F.val j)
  rw [Fintype.sum_sum_type]
  simp [hz]

omit [DecidableEq I] [Fintype I] in
lemma adjust (F : Frame I) [Nonempty F.J] {U γ : Field I} {δ : ℝ}
    (hu : ∀ x, F.mass x ≤ U x) (hg : ∀ x, 0 ≤ γ x) (hδ : 0 ≤ δ)
    (he : ∀ x, U x - F.mass x ≤ δ * U x + γ x) :
    ∃ g : F.J → Field I, (mk F.J F.inst g).mass = U ∧
      ∀ x, (F.diff g).mass x ≤ δ^2 * U x + 2*γ x := by
  choose v hv hd using fun x => radius (fun j => F.val j x) (U x) ((F.mass_nn x).trans (hu x))
  refine ⟨fun j x => v x j,funext hv,fun x => ?_⟩
  exact le_trans (le_of_eq (hd x)) (radial (F.mass_nn x) (hu x) hδ (hg x) (he x))

end Frame
lemma correct (F : Frame I) {U γ : Field I} {δ b L : ℝ}
    (hu : ∀ x, F.mass x ≤ U x) (hg : ∀ x, 0 ≤ γ x) (hδ : 0 ≤ δ)
    (he : ∀ x, U x - F.mass x ≤ δ * U x + γ x)
    (hb : 0 ≤ b) (ht : ∀ x, F.tail (rho b) L x ≤ δ^2 * heat b U x) :
    ∃ V : Frame I, V.mass = U ∧
      ∀ x, V.tail (rho b) L x ≤ 4*δ^2 * heat b U x + 4*heat b γ x := by
  let _ := F.pad_nonempty
  have hh : ∀ x, F.pad.mass x ≤ U x := by rwa [Frame.pad_mass]
  obtain ⟨g,hg',hd⟩ := F.pad.adjust hh hg hδ (by rwa [Frame.pad_mass])
  refine ⟨Frame.mk F.pad.J F.pad.inst g,hg',fun x => ?_⟩
  have hl := F.pad.tail_diff (rho b) x (rho_sq hb) L g
  rw [F.pad_tail (rho_sq hb)] at hl
  have hs := heat_mono hb hd x
  simp only [heat_add,heat_mul] at hs
  refine hl.trans ?_
  change 2*F.tail (rho b) L x + 2 * heat b (F.pad.diff g).mass x ≤ _
  linarith [ht x]

end FixedHost.Rank
