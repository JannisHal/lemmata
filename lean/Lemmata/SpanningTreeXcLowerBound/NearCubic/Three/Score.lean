module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Center

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Geometric interpolation. The extra lower neighbor pays the
relative error on an upward comparison, even when the lower comparison
uses just the coarsest precision. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} {w : Draw (Role k t) F}
  {L M : Family V} {p q : Pos k t} {P θ : ℝ}
variable [NeZero k] {D X : Finset V} {g : Finset (Pos k t) → ℝ} {R u τ : ℝ}

lemma interpolate {a b v z i j : ℝ} (hr : 1 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 ≤ i) (hw' : 0 ≤ j) (hij : i / R ≤ j)
    (hu : v ≤ factor R*a + z) (hd : v ≤ (1+1/50)*b + z) :
    i*v ≤ i*a + j*b + i*z := by
  by_cases hh : 2*b ≤ a
  · have h : v ≤ a + z := by linarith
    linarith [mul_le_mul_of_nonneg_left h hw,mul_nonneg hw' hb]
  have hp := zero_lt_one.trans_le hr
  have h : v ≤ a + b / R + z := by
    refine hu.trans (add_le_add_left ?_ _)
    rw [factor,add_mul,one_mul,one_div,inv_mul_eq_div]
    refine add_le_add le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith
  have he : i*(b/R) ≤ j*b := by
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hij hb
  linarith [mul_le_mul_of_nonneg_left h hw]

lemma Comparison.ramp (h : Comparison L M w D g R u τ)
    (hp : label w p ∈ D) (hn : ¬Tip p) (hc : coeff p = 1)
    (hi : inc p = {p,q}) (hne : p ≠ q) (hw : wt R p / R ≤ wt R q)
    (hout : label w (parent p) ∉ D) (hclear : Clear (core w) D (label w (parent p)) L) :
    Owed R u τ w D g p := by
  rw [Owed,alpha,ite_eq_right hn,hc,mul_one]
  have hpn := (wt_pos h.ratio p).le
  have hpc : p ∈ crossing w D p := by
    rw [crossing,mem_filter,hi]
    exact ⟨mem_insert_self _ _,fun h => hout (h (mem_image_of_mem _ (show parent p ∈
      ends p from mem_insert_of_mem (mem_singleton_self _))))⟩
  by_cases he : ∃ y ∈ inc p, lab w (ends y) ⊆ D
  · obtain ⟨y,hy,hsub⟩ := he
    have hb := mul_le_mul_of_nonneg_left (h.fine_cross hp hy hsub hpc) hpn
    have ht : wt R p * g (ends p) ≤ spend R w D g p := by
      rw [spend,ite_eq_left hp]
      exact single_le_sum (fun q _ => mul_nonneg (wt_pos h.ratio q).le (h.nn _)) hpc
    linarith [mul_le_mul_of_nonneg_left ht (factor_nn h.fine)]
  · have hy : q ∈ crossing w D p := by rw [full_crossing he,hi]; simp
    obtain ⟨y,hy',heq⟩ := cross_bit hp hy
    have hu : g {p} ≤ factor R*g (ends p) + τ := by
      rw [ends,pair_comm]
      exact h.coarse p _ hout hclear
    have hd : g {p} ≤ (1+1/50)*g (ends q) + τ := by
      rw [heq]
      exact h.basic p _ hy'
    have hx : spend R w D g p ≤ factor u * spend R w D g p :=
      le_mul_of_one_le_left (spend_nn h.ratio _ _ h.nn _) (factor_one h.fine)
    refine le_trans ?_ (add_le_add_left hx _)
    rw [spend,ite_eq_left hp,full_crossing he,hi,sum_insert (by simpa using hne),sum_singleton]
    exact interpolate h.ratio (h.nn _) (h.nn _) hpn (wt_pos h.ratio _).le hw hu hd

lemma Comparison.point (h : Comparison L M w D g R u τ) (p : Pos k t) :
    Owed R u τ w D g p := by
  by_cases hp : label w p ∈ D
  swap
  · exact h.skip (h.outside p hp)
  by_cases hn : Tip p
  · rw [Owed,alpha,ite_eq_left hn,zero_mul,zero_mul,add_zero]
    exact mul_nonneg (factor_nn h.fine) (spend_nn h.ratio _ _ h.nn _)
  rcases p with i | ⟨i,l⟩
  · exact h.unit hp hn (unit_center _ _ _)
  change Owed _ _ _ _ _ _ (x i l)
  cases l using Fin.lastCases with
  | last => exact h.unit hp hn (unit_top _ _ _)
  | cast j =>
    by_cases hs : special L i j w
    · exact h.skip (h.except i j hs)
    obtain ⟨hout,hclear⟩ := h.regular.coarse h.start h.sub hp hs
    have hh : ∃ m : Fin t, j.castSucc = m.succ := by
      have hne := mt (tip_iff i j.castSucc).mpr hn
      exact ⟨j.castSucc.pred hne,(Fin.succ_pred _ _).symm⟩
    obtain ⟨m,hm⟩ := hh
    refine h.ramp (q := x i m.castSucc) hp hn (coeff_x _ _) ?_ ?_ ?_ ?_ ?_
    · rw [hm,inc_succ]
    · rw [hm]
      simp [x,Ne.symm (js_ne m)]
    · rw [hm]
      exact wt_step h.ratio i m
    · rwa [parent_x]
    · rwa [parent_x]

def oneSum (R : ℝ) (g : Finset (Pos k t) → ℝ) := ∑ p, alpha R p*g {p}
def twoSum (R : ℝ) (g : Finset (Pos k t) → ℝ) := ∑ q ∈ edges k t, wt R q*g (ends q)

theorem Comparison.score (h : Comparison L M w D g R u τ) (ht : 0 ≤ τ) :
    oneSum R g ≤ factor u * twoSum R g + (arity k t:ℝ)*τ := by
  have hp (p : Pos k t) (_ : p ∈ univ) :
      alpha R p*g {p} ≤ factor u*spend R w D g p + alpha R p*τ := h.point p
  refine (sum_le_sum hp).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (spend_sum h.ratio _ _ h.nn) (factor_nn h.fine))
    (mul_le_mul_of_nonneg_right (alpha_sum h.ratio _ _) ht)

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
