module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Ball
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Transfer a short leg of a selected tour from its own graph to every
other input. A single bound on distances across candidate edges is
enough. Use either the graph distance or its truncation at two.
-/
variable {I V : Type} {G H : SimpleGraph V} {d k B : ℕ}

def metric (clip : Bool) (G : SimpleGraph V) : Distance V :=
  fun i j => if clip then min 2 (G.dist i j : ℝ) else G.dist i j

def near (G : SimpleGraph V) : Pricing V := by
  classical
  exact {
    cheap i j := decide (G.Adj i j)
    symm i j := decide_eq_decide.mpr ⟨SimpleGraph.Adj.symm,SimpleGraph.Adj.symm⟩
  }

@[simp] lemma near_iff {i j : V} : (near G).cheap i j ↔ G.Adj i j := by simp [near]

lemma short_path (hH : H.Connected)
    (bound : ∀ ⦃i j⦄, G.Adj i j → H.dist i j ≤ B)
    {i j : V} (p : G.Walk i j) : H.dist i j ≤ B*p.length := by
  induction p with
  | nil => simp
  | @cons i b j h p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.mul_succ,Nat.add_comm]
    exact hH.dist_triangle.trans (Nat.add_le_add (bound h) ih)

lemma compare (hG : G.Connected) (hH : H.Connected)
    (bound : ∀ ⦃i j⦄, G.Adj i j → H.dist i j ≤ B) (i j : V) :
    H.dist i j ≤ B*G.dist i j := by
  obtain ⟨p,hp⟩ := (hG i j).exists_walk_length_eq_dist
  simpa only [hp] using short_path hH bound p

variable [Fintype V] {C : Circuit V}

def Short (G : SimpleGraph V) (C : Circuit V) : Prop :=
  ∀ i j, 0 < C.w i j → G.dist i j ≤ 2

lemma lower (hG : G.Connected) (C : Circuit V) (clip : Bool) :
    (C.twiceCost (near G):ℝ) ≤ twice (metric clip G) C := by
  simp only [Circuit.twiceCost,twice,Nat.cast_sum,Nat.cast_mul,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_ofNat]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hi : i = j
  · subst j
    simp [C.zero]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases he : G.Adj i j
  · have hh := SimpleGraph.dist_eq_one_iff_adj.mpr he
    cases clip <;> norm_num [near_iff,he,metric,hh]
  · have hh : (2:ℝ) ≤ G.dist i j := by
      exact_mod_cast hG.one_lt_dist_of_ne_of_not_adj hi he
    cases clip <;> simp [near_iff,he,metric,hh]

lemma Short.exact (hc : Short G C) (hG : G.Connected) (clip : Bool) :
    twice (metric clip G) C = (C.twiceCost (near G):ℝ) := by
  apply le_antisymm _ (lower hG C clip)
  simp only [Circuit.twiceCost,twice,Nat.cast_sum,Nat.cast_mul,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_ofNat]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hw : 0 < C.w i j
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases he : G.Adj i j
    · have hh := SimpleGraph.dist_eq_one_iff_adj.mpr he
      cases clip <;> norm_num [near_iff,he,metric,hh]
    · have hh : (G.dist i j:ℝ) ≤ 2 := by exact_mod_cast hc i j hw
      cases clip <;> simp [near_iff,he,metric,hh]
  · simp [Nat.eq_zero_of_not_pos hw]

variable [DecidableEq I] {F : Cube I → SimpleGraph V}

theorem Scope.selected (P : Scope F d k) (clip : Bool)
    (hc : ∀ x, (F x).Connected)
    (bound : ∀ x y, ∀ ⦃i j⦄, (F x).Adj i j → (F y).dist i j ≤ B)
    {x : Cube I} (hs : Short (F x) C) :
    Selected (metric clip ∘ F) C (budget d k (2*B)) ((2:ℝ)*B) := by
  intro i j hw
  have hh (y : Cube I) : (F y).dist i j ≤ 2*B := by
    rw [Nat.mul_comm]
    exact (compare (hc x) (hc y) (bound x y) i j).trans (Nat.mul_le_mul_left _ (hs i j hw))
  refine ⟨?_,P.look i (2*B),P.size _ _,?_⟩
  · intro y
    have hu : ((F y).dist i j:ℝ) ≤ 2*B := by exact_mod_cast hh y
    simp only [Function.comp_apply,metric]
    split <;> exact ⟨by positivity,by first | exact hu | exact (min_le_right _ _).trans hu⟩
  · intro y z he
    have hv : (F y).dist i j = (F z).dist i j := P.distance hc hh y z he
    simp [metric,hv]

end FixedHost.Rank.Graphic
