module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Select

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A common bound for the auxiliary exclusions and the small means,
over all choices of the clipped function. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k t n : ℕ} {b a' R τ σ μ u ε : ℝ} {f g : Finset V → ℝ} {w : Draw (Role k t) F}
    {J : Finset (Pos k t)} {D : Finset V} {L M : Family V}
variable {q : ℕ}

def ambient (n : ℕ) (μ τ : ℝ) (f : Finset V → ℝ) (w : Draw (Role k t) F) :=
  (∃ X, Covers (core w) X (wall n (arity k t) μ F f)) ∧
  Silent n (arity k t) μ τ F (core w) f

def quietFee (s : ℕ) (μ τ : ℝ) := 4*(s+1:ℝ)^3 * (8*(9*μ/τ))

def ambientFee (m s q : ℕ) (μ τ : ℝ) :=
  fourPrice (wallPrice m) (radius q m) s m + (quietFee s μ τ + (m+2)*quietFee s μ τ)

lemma cutoff (m : ℕ) (hμ : (1/4:ℝ)^q ≤ μ) :
    (2:ℝ)^m * (1/4)^q ≤ threshold m μ :=
  mul_le_mul_of_nonneg_left hμ (by positivity)

lemma buffer_bill [NeZero m] (G : Finset V) (hq : 0 < q)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1) (hμ : (1/4:ℝ)^q ≤ μ) :
    bill (buffer m μ G f) (radius q m) ≤ 2 * LinearLayer.budget m := by
  have hp := radius_pos hq m
  rw [two_mul]
  refine (bill_union _ _ hp.le).trans (add_le_add ?_
    (extra_bill G _ hq (width_pos m) (width_le m) hf hf' (cutoff m hμ)))
  refine le_trans ?_ (extra_bill G (fine m) hq zero_lt_one le_rfl hf hf' (cutoff m hμ))
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ hp.le (radius_base hq m) _

lemma wall_bill [NeZero m] (n : ℕ) (G : Finset V) (hq : 0 < q)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1)
    (hμ : (1/4:ℝ)^q ≤ μ) :
    bill (wall n m μ G f) (radius q m) ≤ wallPrice m := by
  have hp := radius_pos hq m
  have hc := clip_chain n hf
  refine (bill_union _ _ hp.le).trans (le_trans (add_le_add (buffer_bill G hq hf hf' hμ)
    ((bill_bi _ _ hp.le).trans
      (sum_le_sum (fun t _ => buffer_bill G hq (hc.nn t) (hc.cap t) hμ)))) ?_)
  rw [sum_const,nsmul_eq_mul,card_range,wallPrice]
  push_cast
  exact le_of_eq (by ring)

lemma ambient_prob [Nonempty ↥F] [NeZero k] (n : ℕ) (hq : 0 < q)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1)
    (hμ : (1/4:ℝ)^q ≤ μ) (ht : 0 < τ)
    (hs : 2*(arity k t:ℝ)^2 ≤ F.card*base q)
    (hb : (arity k t:ℝ) ≤ F.card*radius q (arity k t)) :
    avg (fun w : Draw (Role k t) F => test (¬ambient n μ τ f w)) ≤
      ambientFee (arity k t) F.card q μ τ := by
  let a := arity k t
  let L := wall n a μ F f
  let U := fun g (w : Draw (Role k t) F) => test (¬quiet F (core w) μ τ g)
  have hh (w : Draw (Role k t) F) : test (¬ambient n μ τ f w) ≤
      test (crowd L (core w)) + (U f w + ∑ l ∈ range (a+2), U (clipped n f l) w) := by
    have hn l (_ : l ∈ range (a+2)) : 0 ≤ U (clipped n f l) w := test_nn _
    by_cases h : ambient n μ τ f w
    · rw [no (not_not.mpr h)]
      exact add_nonneg (test_nn _) (add_nonneg (test_nn _) (sum_nonneg hn))
    refine (test_le _).trans (le_of_not_gt ?_)
    intro hx
    have hw : U f w + ∑ l ∈ range (a+2), U (clipped n f l) w < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_left (test_nn _)) hx
    apply h
    refine ⟨?_,?_,fun l hl => ?_⟩
    · by_contra he
      exact not_lt.mpr (le_add_of_le_of_nonneg (yes (show crowd L (core w) from he)).ge
        (add_nonneg (test_nn _) (sum_nonneg hn))) hx
    · by_contra he
      exact not_lt.mpr (le_add_of_le_of_nonneg (yes he).ge (sum_nonneg hn)) hw
    · by_contra he
      exact not_lt.mpr (le_add_of_nonneg_of_le (test_nn _)
        ((yes he).ge.trans (single_le_sum hn (mem_range.mpr (Nat.lt_succ_of_le hl))))) hw
  have he : (univ : Finset (Role k t)).card = arity k t := by rw [card_univ,card_role,arity]
  have hv {g : Finset V → ℝ} (hg : ∀ X, 0 ≤ g X) (hg' : ∀ X, g X ≤ 1) :
      avg (U g) ≤ quietFee F.card μ τ :=
    quiet_chance univ hq (by rwa [he]) hμ ht hg hg'
  have hwall := crowd_prob F (radius_pos hq a) ((radius_base hq a).trans (base_le hq))
    (wall_bill n F hq hf hf' hμ) (univ : Finset (Role k t)) (by rwa [he])
  rw [he] at hwall
  refine (avg_mono hh).trans ?_
  rw [avg_add,avg_add,avg_sum _ (fun l => U (clipped n f l))]
  refine add_le_add hwall (add_le_add (hv hf hf') ?_)
  have hc := clip_chain n hf
  refine (sum_le_sum fun l _ => hv (hc.nn l) (hc.cap l)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_ofNat]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
