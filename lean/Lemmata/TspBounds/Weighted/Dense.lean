module

public import Lemmata.TspBounds.Weighted.Extremes
public import Lemmata.TspBounds.Common.Components

@[expose] public section

namespace Lemmata.TspBounds

/-! Any confined component supplies two ports per used row, with at
least two ports per visited list. Apply the small-set count independently
in each copy, before deciding how to merge the cycles. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k n K : ℕ} {w : Wiring (k+1) n} {y : Clean w} {f : Region k n}

lemma group_bound (h : (input y).Stable (factorEdges y) f) (hc : Confined y f)
    (x : City (k+1) n) (hx : f x) : 2 ≤ #(groupPorts y x.1.1 f (name x.1)) := by
  obtain ⟨⟨b,⟨v,j⟩,s⟩,r⟩ := x
  have ha := (factor_structure y h _ _).mp hx
  fin_cases s
  · exact from_hub h hc j ha
  · exact from_leaf h hc j false ha
  · exact from_leaf h hc j true ha

lemma active_row {b p} (hp : p ∈ active y b f) : p.1 ∈ rows y b f :=
  (rows_iff _).mpr ⟨p.2,(mem_filter.mp hp).2⟩

lemma has_row (h : (input y).Stable (factorEdges y) f) (hc : Confined y f)
    (x : City (k+1) n) (hx : f x) : (rows y x.1.1 f).Nonempty := by
  obtain ⟨p,hp⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le (group_bound h hc x hx))
  exact ⟨_,active_row (mem_filter.mp hp).1⟩

lemma crowded (h : (input y).Stable (factorEdges y) f) (hc : Confined y f) (b : Bool) :
    Dense (label w) (rows y b f) := by
  have ha := active_card h b
  refine ⟨active y b f,fun p hp => mem_product.mpr ⟨active_row hp,mem_univ _⟩,ha,?_⟩
  let V := (active y b f).image (label w)
  suffices hh : 2*V.card ≤ #(active y b f) by
    change V.card ≤ _
    omega
  calc
    _ = ∑ _v ∈ V, 2 := by simp [mul_comm]
    _ ≤ ∑ v ∈ V, #(groupPorts y b f v) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact group_bound h hc (contact w b p) ((active_iff _).mp hp).2
    _ ≤ _ := by
      unfold groupPorts
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

open scoped Classical in
def classes (y : Clean w) := univ.image ((input y).part (factorEdges y))

def piece (y : Clean w) (C : Finset (City (k+1) n)) (x : City (k+1) n) :=
  (input y).part (factorEdges y) x = C

open scoped Classical in
def internal (y : Clean w) (b : Bool) :=
  (classes y).filter fun C => Confined y (piece y C) ∧ (rows y b (piece y C)).Nonempty

lemma piece_stable (C) : (input y).Stable (factorEdges y) (piece y C) := part_stable C

theorem internal_bound (y : Clean w) (b : Bool) (hk : K ≤ Fintype.card (Name n)) :
    (K:ℝ) * #(internal y b) ≤ 6*(k+1:ℝ)*n + K * small (label w) K := by
  classical
  let S (C : ↥(internal y b)) := rows y b (piece y C.val)
  have he (C : ↥(internal y b)) :
      Confined y (piece y C.val) ∧ (S C).Nonempty := (mem_filter.mp C.property).2
  have hd (C D : ↥(internal y b)) (r) (hr : r ∈ S C) (hs : r ∈ S D) : C = D := by
    obtain ⟨x,hx,hy⟩ := same_row (piece_stable _) hr hs
    exact Subtype.ext (hx.symm.trans hy)
  have hu := count_dense (label w) S (fun C => (he C).2) hd
    (fun C => crowded (piece_stable _) (he C).1 b) hk
  simpa only [Fintype.card_coe,row_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    using hu

end TspWeighted
