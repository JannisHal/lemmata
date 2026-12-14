module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Cross

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A center and an arm's top have unit incident weights. Either
all incidences are available, or one is lost but we have precision u. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} {w : Draw (Role k t) F}
  {L M : Family V} {p q : Pos k t} {P θ : ℝ}
variable [NeZero k] {D X : Finset V} {g : Finset (Pos k t) → ℝ} {R u τ : ℝ}

def Owed (R u τ : ℝ) (w : Draw (Role k t) F) (D : Finset V)
    (g : Finset (Pos k t) → ℝ) (p : Pos k t) :=
  alpha R p*g {p} ≤ factor u*spend R w D g p + alpha R p*τ

def UnitNode (R : ℝ) (p : Pos k t) :=
  wt R p = 1 ∧ ∀ q ∈ inc p, wt R q = 1

lemma unit_center (R : ℝ) (t : ℕ) (i : Fin k) : UnitNode R (c t i) := by
  refine ⟨rfl,fun q hq => ?_⟩
  have hh := inc_c t i hq
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · rfl
  · rfl
  · exact wt_top _ _ _

lemma unit_top (R : ℝ) (t : ℕ) (i : Fin k) : UnitNode R (topX t i) := by
  refine ⟨wt_top _ _ _,fun q hq => ?_⟩
  cases t with
  | zero =>
    change q ∈ inc (tip 0 i) at hq
    rw [inc_tip,mem_singleton] at hq
    rw [hq]
    exact wt_top _ _ _
  | succ t =>
    change q ∈ inc (x i (Fin.last t).succ) at hq
    rw [inc_succ,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact wt_top _ _ _
    · simp [wt]

lemma UnitNode.spend (hh : UnitNode R p) (hp : label w p ∈ D) :
    spend R w D g p = ∑ q ∈ crossing w D p, g (ends q) := by
  rw [ThreeLog.spend,ite_eq_left hp]
  apply sum_congr rfl
  intro q hq
  rw [hh.2 q (mem_filter.mp hq).1,one_mul]

lemma Comparison.unit (h : Comparison L M w D g R u τ)
    (hp : label w p ∈ D) (hn : ¬Tip p) (hh : UnitNode R p) : Owed R u τ w D g p := by
  rw [Owed,alpha,ite_eq_right hn,hh.1,one_mul,hh.spend hp]
  by_cases hi : ∃ q ∈ inc p, lab w (ends q) ⊆ D
  · obtain ⟨q,hq,hd⟩ := hi
    have he := h.regular.edge_eq (mem_filter.mp hq).1 h.start h.sub hd
    have hc : ((crossing w D p).card:ℝ) = coeff p := by
      rw [cut_crossing h.regular.inj hq he,card_erase_of_mem hq,coeff,no hn,add_zero,
        Nat.cast_sub (card_pos.mpr ⟨q,hq⟩),Nat.cast_one]
    have hs := sum_le_sum (fun _ hz => h.fine_cross hp hq hd hz)
    rwa [sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc] at hs
  · have hc : ((crossing w D p).card:ℝ) = coeff p + 1 := by
      rw [full_crossing hi,coeff,no hn]
      ring
    have he : ∀ y ∈ crossing w D p, g {p} ≤ (1+1/50)*g (ends y) + τ := by
      intro y hy
      obtain ⟨z,hz,heq⟩ := cross_bit hp hy
      rw [heq]
      exact h.basic p z hz
    have hs := sum_le_sum he
    rw [sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc] at hs
    have hn' := spend_nn h.ratio w D h.nn p
    rw [hh.spend hp] at hn'
    have hd := coeff_nn p
    have hz : coeff p*(1+1/50) ≤ (coeff p+1)*factor u := by
      linarith [mul_le_mul_of_nonneg_left (factor_one h.fine)
        (show 0 ≤ coeff p+1 by linarith),coeff_le p]
    apply le_of_mul_le_mul_left _ (show 0 < coeff p+1 by linarith)
    linarith [mul_le_mul_of_nonneg_left hs hd,mul_le_mul_of_nonneg_right hz hn']

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
