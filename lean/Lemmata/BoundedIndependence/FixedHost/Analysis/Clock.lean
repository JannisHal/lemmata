module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Frame
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

/-!
Use additive time for noise and relative error in the square norm.
At positive time t the derivative budget 2t lies between 1−ρ² and
(1−ρ²)/ρ². The same parameter can be used throughout the splitting tree.
-/
def rho (t : ℝ) := Real.exp (-t)
def heat (t : ℝ) := noise (I := I) (rho t)
def len (f : Field I) := Real.sqrt (square f)

lemma rho_add (a b : ℝ) : rho (a+b) = rho a * rho b := by
  rw [rho,neg_add,Real.exp_add]; rfl

lemma rho_pos (a : ℝ) : 0 < rho a := Real.exp_pos _

lemma rho_le {a : ℝ} (ha : 0 ≤ a) : rho a ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

lemma rho_sq {a : ℝ} (ha : 0 ≤ a) : rho a ^ 2 ≤ 1 :=
  pow_le_one₀ (rho_pos _).le (rho_le ha)

lemma rho_upper (a : ℝ) : 1 - rho a^2 ≤ 2*a := by
  rw [rho,sq,← Real.exp_add]
  linarith [Real.add_one_le_exp (-a + -a)]

lemma rho_lower (a : ℝ) : rho a^2 * (2*a) ≤ 1 - rho a^2 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a+a)) (sq_nonneg (rho a))
  have he : rho a^2 * Real.exp (a+a) = 1 := by
    rw [rho,sq,← Real.exp_add,← Real.exp_add,show -a + -a + (a+a) = 0 by ring,Real.exp_zero]
  linarith

@[simp] lemma heat_zero (f : Field I) : heat 0 f = f := by simp [heat,rho]

lemma heat_comp (a b : ℝ) (f : Field I) : heat b (heat a f) = heat (a+b) f := by
  rw [heat,heat,heat,noise_comp,mul_comm,rho_add]

lemma heat_nn {a : ℝ} (ha : 0 ≤ a) {f : Field I} (hf : ∀ x, 0 ≤ f x)
    (x : Cube I) : 0 ≤ heat a f x := noise_nn (rho_sq ha) hf x

lemma heat_mono {a : ℝ} (ha : 0 ≤ a) {f g : Field I} (h : ∀ x, f x ≤ g x)
    (x : Cube I) : heat a f x ≤ heat a g x := noise_mono (rho_sq ha) h x

lemma heat_add (a : ℝ) (f g : Field I) :
    heat a (fun x => f x + g x) = fun x => heat a f x + heat a g x := noise_add _ _ _

lemma heat_sub (a : ℝ) (f g : Field I) :
    heat a (fun x => f x - g x) = fun x => heat a f x - heat a g x := noise_sub _ _ _

lemma heat_mul (a c : ℝ) (f : Field I) :
    heat a (fun x => c*f x) = fun x => c * heat a f x := noise_mul _ _ _

lemma heat_const (a c : ℝ) (x : Cube I) : heat a (fun _ => c) x = c := noise_const _ _ _

lemma len_nn (f : Field I) : 0 ≤ len f := Real.sqrt_nonneg _

lemma len_sq (f : Field I) : len f ^ 2 = square f := Real.sq_sqrt (square_nonneg _)

lemma len_mono {f g : Field I} (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    len f ≤ len g :=
  Real.sqrt_le_sqrt (expect_le_expect fun x _ => pow_le_pow_left₀ (hf x) (h x) _)

lemma len_mul {c : ℝ} (hc : 0 ≤ c) (f : Field I) : len (fun x => c*f x) = c * len f := by
  simp only [len,square,mul_pow,← mul_expect,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

lemma len_add (f g : Field I) : len (fun x => f x + g x) ≤ len f + len g := by
  have hfg : square (fun x => f x + g x) = square f + 2*dot f g + square g := by
    simp only [square,dot,mul_expect,← expect_add_distrib]
    exact expect_congr rfl fun _ _ => by ring
  have hc : dot f g ≤ len f * len g := by
    have hh := cauchy f g
    rw [← len_sq,← len_sq,← mul_pow] at hh
    nlinarith [mul_nonneg (len_nn f) (len_nn g)]
  have he := len_sq (fun x => f x + g x)
  rw [hfg,← len_sq,← len_sq] at he
  nlinarith [len_nn f,len_nn g]

lemma len_heat {a : ℝ} (ha : 0 ≤ a) (f : Field I) : len (heat a f) ≤ len f :=
  Real.sqrt_le_sqrt (square_noise (rho_sq ha) f)

end FixedHost.Rank
