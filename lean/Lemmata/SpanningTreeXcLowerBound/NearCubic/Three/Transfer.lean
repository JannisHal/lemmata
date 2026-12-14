module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Buffer

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Comparison and scaling back to the coefficient chosen by a column. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k t n : ℕ} {b a' R τ σ μ u ε : ℝ} {f g : Finset V → ℝ} {w : Draw (Role k t) F}
    {J : Finset (Pos k t)} {D : Finset V} {L M : Family V}

structure Control (n : ℕ) (w : Draw (Role k t) F) (b : ℝ) (f : Finset V → ℝ) : Prop where
  nn : ∀ X, 0 ≤ f X
  cap : ∀ X, f X ≤ 1
  pos : 0 ≤ b
  size : b ≤ n
  zero : atZero w f
  single : ∀ p, ∀ X ⊆ F, X ∩ core w = pattern w {p} → b*f X ≤ 3

variable [NeZero k]

lemma Stable.compare (hd : Stable F (core w) D (arity k t) (fine (arity k t)) σ f)
    (h : Regular L M w) (hf : ∀ X, 0 ≤ f X) (hz : gain w f ∅ = 0) (he : Light w f σ L)
    (hr : 1 ≤ R) (hr' : R ≤ fine (arity k t)) (hu : 1 ≤ u) (hu' : u ≤ fine (arity k t))
    (hl : chart (arity k t) σ R F f ⊆ L) (hm : chart (arity k t) σ u F f ⊆ M) :
    Comparison L M w D (gain w f) R u (80*σ) := by
  refine ⟨h,hl (strong_sub hd.member),hd.inside,hr,hu,gain_nn w hf,?_,
    he.loses hf hd hz (fine_one _),?_,?_,?_⟩
  · intro p hp
    have hh := hd.adj le_rfl (fine_one _) hp (Or.inl rfl) (switch w ∅ p)
    unfold gain at hz
    simpa only [gain,insert_empty_eq,hz,mul_zero,zero_add] using hh
  · intro p z ht
    have hh := hd.adj le_rfl (fine_one _) ht (Or.inl rfl)
      (fun i hi hne => (switch w {p} z i hi hne).symm)
    simpa only [gain,mul_one] using hh
  · intro p z ht hc
    exact hd.adj hr hr' ht (Or.inr fun E hh => hc E (hl hh))
      (fun i hi hne => (switch w {p} z i hi hne).symm)
  · intro p z ht hc
    exact hd.adj hu hu' ht (Or.inr fun E hh => hc E (hm hh))
      (fun i hi hne => (switch w {p} z i hi hne).symm)

def Score (R : ℝ) (w : Draw (Role k t) F) (b : ℝ) (f : Finset V → ℝ) (e : ℝ) :=
  (∑ p, alpha R p * (b*gain w f {p})) ≤
    factor (fine (arity k t)) * (∑ q ∈ edges k t, wt R q * (b*gain w f (ends q))) + e

lemma Score.enlarge {e e' : ℝ} (h : Score R w b f e) (hle : e ≤ e') :
    Score R w b f e' := le_trans h (by gcongr)

lemma Score.of_gain {e : ℝ} (hr : 1 ≤ R)
    (h : oneSum R (gain w g) ≤ factor (fine (arity k t))*twoSum R (gain w g) + e)
    (hc : 0 ≤ a') (he : ∀ p, a'*gain w g {p} = b*gain w f {p})
    (hle : ∀ q ∈ edges k t, a'*gain w g (ends q) ≤ b*gain w f (ends q)) :
    Score R w b f (a'*e) := by
  unfold Score
  simp_rw [← he,mul_left_comm (alpha _ _) a']
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  rw [mul_add,mul_left_comm a' (factor _)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (factor_nn (fine_one _))) le_rfl
  rw [twoSum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hle q hq) (wt_pos hr _).le

lemma zero_score (R : ℝ) (w : Draw (Role k t) F) (f : Finset V → ℝ) :
    Score R w 0 f 0 := by simp [Score]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
