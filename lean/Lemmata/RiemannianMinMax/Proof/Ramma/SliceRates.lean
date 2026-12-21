module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Cost

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian

noncomputable section SliceRates

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {D ξ : ℝ}

/-- **Corollary 27.** The same relative oracle also works as a standalone
solver. The block length and the restart count are fixed before the run. -/
theorem relative_rate [HasExpMap M T] {A : Domain M D ξ} {a : Scale} {f : M → ℝ} {g : ∀ x, T x}
    (h : Slice A a f g) (ha : 0 < a.μ) {u : M} (hu : u ∈ A.X) {ε : ℝ} (hε : 0 < ε) : (
    let m := blockSize ξ a
    let L := Real.logb 2 ((a.μ/8*D^2)/ε) / 2
    let n := ⌈L⌉₊ + 1
    let r := repeatCall (block A a g m) u n
    r.1 ∈ A.X ∧ (∀ p ∈ A.X, f r.1 - f p ≤ ε) ∧ r.2 = n*blockCost A a m ∧
      (r.2:ℝ) ≤ 2700*(plan A a).Z*ξ^2*Real.sqrt (max 1 a.ratio)*max 1 (blockLog A a)*max 1 L) := by
  intro m L n r
  let j := ⌈L⌉₊
  obtain ⟨p,hp,hmin⟩ := A.comp.exists_isMinOn ⟨_,hu⟩ h.cont
  obtain ⟨hx,hgap,hcost⟩ := restart_spec h ha hu hp (fun _ hz => hmin hz) j
  refine ⟨hx,?_,hcost,?_⟩
  · intro y hy
    have hb : Real.logb 2 ((a.μ/8*D^2)/ε) ≤ ↑(2*j) := by
      push_cast
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (Nat.le_ceil L) |>.trans_eq (mul_comm ..)
    have he : f r.1 - f p ≤ (1/2:ℝ)^(2*j)*(a.μ/8*D^2) := by
      rw [pow_mul,show (1/2:ℝ)^2 = 1/4 by norm_num,mul_left_comm,← mul_assoc]
      exact hgap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (A.diam _ hu _ hp) 2)
        (by positivity))
    exact (sub_le_sub_left (hmin hy) _).trans (rabr_distance_budget (by positivity) hε he hb)
  · have hn : (n:ℝ) ≤ 3*max 1 L := by
      unfold n
      push_cast
      linarith only [ceil_bound (by positivity : 0 ≤ max 1 L) (le_max_right (1:ℝ) L),le_max_left (1:ℝ) L]
    have hc := four_bound ha (le_refl (plan A a).Z) (le_max_left 1 (blockLog A a))
      (le_max_right ..) (le_max_left 1 a.ratio) (le_max_right ..)
    simp only [fourCost,Nat.cast_mul,Nat.cast_ofNat] at hc
    change (r.2:ℝ) ≤ _
    have he : r.2 = n*blockCost A a m := hcost
    rw [he,Nat.cast_mul,mul_comm]
    have hb := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ max 1 L)
    have hh := mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ blockCost A a m)
    unfold m at *
    linarith only [hb,hh]

end SliceRates
end Lemmata.RiemannianMinMax.Ramma
