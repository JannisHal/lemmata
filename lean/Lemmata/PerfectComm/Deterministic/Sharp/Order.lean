module

public import Lemmata.PerfectComm.Deterministic.Sharp.Rows

@[expose] public section

/-! Any ordering of a large set has many vertices with at least one
unit of forward neighbor mass. Ties are allowed in both directions. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

omit [Fintype α] in
theorem forward_sum (nn : NN w) (F : SimpleGraph α) (T : Finset α) (f : α → ℝ) :
    ∑ x ∈ T, w x * deg F w T x ≤ 2 * ∑ x ∈ T, w x * deg F w (upper T f (f x)) x := by
  rw [two_mul]
  simp only [deg,upper,nbr,Weighted.mass,sum_filter,mul_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [@SimpleGraph.adj_comm _ F y x,mul_comm (w y)]
  by_cases a : F.Adj x y
  · have l := mul_nonneg (nn x) (nn y)
    rcases le_total (f x) (f y) with q|q
    · simp [a,q]; split <;> simp [l]
    · simp [a,q]; split <;> simp [l]
  · simp [a]

theorem Blocked.bad_mass {p : CutScale} (h : Blocked p G w V) (f : Way G F) (s : α → ℝ)
    (u : Form G w V i (bad F w X s)) (hi : i+1 ≤ 32) :
    Weighted.mass w (bad F w X s) < p.B := by
  let T := bad F w X s
  let A := lower T (deg F w T) p.d
  have sm : Weighted.mass w A < p.A := h.few f u hi
  have cap (x) (hx : x ∈ T) : deg F w (upper T s (s x)) x ≤ 1 := by
    have le : upper T s (s x) ⊆ upper X s (s x) := filter_subset_filter _ (filter_subset ..)
    exact (h.nn.dmono F le _).trans (mem_filter.mp hx).2.le
  have up : ∑ x ∈ T, w x * deg F w T x ≤ 2 * (Weighted.mass w T * 1) :=
    (forward_sum h.nn F T s).trans (mul_le_mul_of_nonneg_left (h.nn.sum_upper cap) (by norm_num))
  have hi (x) (hx : x ∈ T \ A) : p.d ≤ deg F w T x := by
    obtain ⟨xt,xa⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun t => xa (mem_filter.mpr ⟨xt,t.le⟩)
  have bd := (h.nn.sum_lower hi).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun x _ _ => mul_nonneg (h.nn x) (h.nn.dpos F T x)))
  change Weighted.mass w T < p.B
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr p.den).le
  have sm' := mul_lt_mul_of_pos_right sm (show 0 < p.d by linarith [p.den])
  have part := mul_le_mul_of_nonneg_right (h.nn.diff T A) (show 0 ≤ p.d by linarith [p.den])
  linarith only [up,sm',bd,part,p.tail]

omit [Fintype α] in
theorem threshold {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (nn : NN w) (big : b+c ≤ Weighted.mass w H) (s : α → ℝ) :
    ∃ t ∈ H, b ≤ Weighted.mass w (upper H s (s t)) ∧ c ≤ Weighted.mass w (lower H s (s t)) := by
  let R := H.filter (fun t => b ≤ Weighted.mass w (upper H s (s t)))
  have non : R.Nonempty := by
    obtain ⟨x,xh,min⟩ := exists_min_image H s (nonempty_mass (by linarith : 0 < Weighted.mass w H))
    have full : H ⊆ upper H s (s x) := fun y hy => mem_filter.mpr ⟨hy,min y hy⟩
    exact ⟨x,mem_filter.mpr ⟨xh,(show b ≤ Weighted.mass w H by linarith).trans (nn.mono full)⟩⟩
  obtain ⟨t,tR,top⟩ := exists_max_image R s non
  refine ⟨t,(mem_filter.mp tR).1,(mem_filter.mp tR).2,?_⟩
  let L := lower H s (s t)
  by_contra! little
  change Weighted.mass w L < c at little
  have rest : b < Weighted.mass w (H \ L) := by linarith only [big,little,nn.diff H L]
  obtain ⟨y,hy,min⟩ := exists_min_image (H \ L) s (nonempty_mass (by linarith : 0 < Weighted.mass w (H \ L)))
  have sub : H \ L ⊆ upper H s (s y) := fun x hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,min x hx⟩
  have yH := (mem_sdiff.mp hy).1
  have yR : y ∈ R := mem_filter.mpr ⟨yH,rest.le.trans (nn.mono sub)⟩
  exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨yH,top y yR⟩)

end Lemmata.PerfectComm.StabGen.Sharp
