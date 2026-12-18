module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Assembly
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Separate numerical and combinatorial hypotheses. The yes certificate
is an undirected 2-factor with a bound on total vertex weight divided
by the least weight of a cycle.
-/
def scale (regular : Bool) : ℕ := if regular then 60 else 36
def threshold (regular : Bool) : ℝ := if regular then 1.00353 else 1.00588
def beta : ℝ := 1.000001
def gamma : ℝ := 1.0000008

variable {N m g n a b : ℕ} {regular : Bool} {α : ℝ}

lemma separation : gamma < beta := by norm_num [beta,gamma]
lemma positive : 0 ≤ beta := by norm_num [beta]

structure Size (N m : ℕ) (regular : Bool) : Prop where
  many : 0 < m
  lo : scale regular*m ≤ N
  hi : 1000*N ≤ (1000*scale regular+1)*m

namespace Size
variable (h : Size N m regular)
include h

lemma base : 36*m ≤ N := by
  have hh : 36 ≤ scale regular := by cases regular <;> decide
  exact (Nat.mul_le_mul_right _ hh).trans h.lo

lemma three : 3 ≤ N := by have := h.base; have := h.many; omega

lemma no (hα : α ≤ threshold regular) (ha : 20000*N+4238*m ≤ 10000*a) :
    2*N*α*beta ≤ (a:ℝ) := by
  have hx : (20000:ℝ)*N+4238*m ≤ 10000*a := by exact_mod_cast ha
  have hh : (1000:ℝ)*N ≤ (1000*(scale regular:ℝ)+1)*m := by exact_mod_cast h.hi
  have hb := positive
  have hm := Nat.cast_nonneg (α := ℝ) m
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hα (show 0 ≤ (2:ℝ)*N by positivity)) hb) ?_
  cases regular <;> norm_num [beta,scale,threshold] at hh ⊢ <;> linarith

lemma yes (hg : 0 < g) (hq : 500000*b ≤ 7*m*g) (hn : g*(2+n) ≤ 2*b) :
    ((2*(N+n):ℕ):ℝ) ≤ 2*N*gamma := by
  have ht : 500000*n ≤ 14*m := by
    apply Nat.le_of_mul_le_mul_right _ hg
    nlinarith
  have hh : (500000:ℝ)*n ≤ 14*m := by exact_mod_cast ht
  have he : (36:ℝ)*m ≤ N := by exact_mod_cast h.base
  push_cast
  unfold gamma
  linarith [Nat.cast_nonneg (α := ℝ) m]

end Size

end FixedHost.Rank.Graphic
