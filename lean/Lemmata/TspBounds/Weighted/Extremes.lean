module

public import Lemmata.TspBounds.Weighted.Projection

@[expose] public section

namespace Lemmata.TspBounds

/-! Follow a clean chain in both directions. Unless a component uses
an inter-copy link, its leftmost and rightmost hubs in a list must
lead to distinct leaves. A leaf without a hub uses its single slot. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k n : ℕ} {w : Wiring (k+1) n}

def Confined (y : Clean w) (f : Region k n) : Prop :=
  ∀ b v a, f (rim k b v a) → 0 < chosen w y.val (loose k v a) → False

def groupPorts (y : Clean w) (b : Bool) (f : Region k n) (v : Name n) :=
  (active y b f).filter fun p => label w p = v

variable {y : Clean w} {b : Bool} {f : Region k n} {v : Name n}

lemma passage (h : (input y).Stable (factorEdges y) f) (p : Block (k+1) n) (a : Bool)
    (hu : y.val (.inl (root p a)) = false) : f (H b p 0) ↔ f (F b p a 0) := by
  refine ((factor_structure y h) (b,p,0) (if a then 3 else 2)).symm.trans ?_
  exact wire_stable h (branch b p a) (show 0 < (!y.val (.inl (root p a))).toNat by simp [hu])

lemma left_leaf (h : (input y).Stable (factorEdges y) f) (hc : Confined y f) (j : Fin (k+1))
    (hj : f (H b (v,j) 0)) : ∃ t, f (F b (v,t) false 0) := by
  induction j using Fin.induction with
  | zero =>
    cases hu : y.val (.inl (root (v,0) false)) with
    | false => exact ⟨0,(passage h _ _ hu).mp hj⟩
    | true => exact (hc b v false hj (show 0 < (y.val (.inl (root (v,0) false))).toNat
        by simp [hu])).elim
  | succ j ih =>
    cases hu : y.val (.inl (root (v,j.succ) false)) with
    | false => exact ⟨_,(passage h _ _ hu).mp hj⟩
    | true =>
      change y.val (.inl (v,j.succ.castSucc)) = true at hu
      rw [Fin.castSucc_succ] at hu
      have hh := wire_stable h (mid b v j) (show 0 < (y.val (.inl (v,j.castSucc.succ))).toNat
        by simp [hu])
      exact ih ((factor_structure y h _ 5).mp (hh.mpr hj))

lemma right_leaf (h : (input y).Stable (factorEdges y) f) (hc : Confined y f) (j : Fin (k+1))
    (hj : f (H b (v,j) 0)) : ∃ t, f (F b (v,t) true 0) := by
  induction j using Fin.reverseInduction with
  | last =>
    cases hu : y.val (.inl (root (v,Fin.last k) true)) with
    | false => exact ⟨_,(passage h _ _ hu).mp hj⟩
    | true =>
      change y.val (.inl (v,(Fin.last k).succ)) = true at hu
      rw [Fin.succ_last] at hu
      exact (hc b v true ((factor_structure y h _ 5).mpr hj)
        (show 0 < (y.val (.inl (v,Fin.last (k+1)))).toNat by simp [hu])).elim
  | cast j ih =>
    cases hu : y.val (.inl (root (v,j.castSucc) true)) with
    | false => exact ⟨_,(passage h _ _ hu).mp hj⟩
    | true =>
      change y.val (.inl (v,j.castSucc.succ)) = true at hu
      have hh := wire_stable h (mid b v j) (show 0 < (y.val (.inl (v,j.castSucc.succ))).toNat
        by simp [hu])
      exact ih (hh.mp ((factor_structure y h _ 5).mpr hj))

lemma claim_port (h : (input y).Stable (factorEdges y) f) (j : Fin (k+1)) (a : Bool)
    (hj : f (F b (v,j) a 0)) (c : Color) (hc : activity y.val ((v,j),a,c) = true) :
    slots w ((v,j),a,c) ∈ groupPorts y b f v := by
  refine mem_filter.mpr ⟨(slot_iff _).mpr ⟨hc,(factor_structure y h _ _).mpr hj⟩,?_⟩
  exact congrArg (fun s : Slot (k+1) n => s.1.1) ((slots w).symm_apply_apply ((v,j),a,c))

lemma paired (h : (input y).Stable (factorEdges y) f) (j : Fin (k+1)) (a : Bool)
    (hj : f (F b (v,j) a 0)) :
    ∃ c : Color, c ≠ 0 ∧ slots w ((v,j),a,c) ∈ groupPorts y b f v := by
  cases hu : y.val (.inr ((v,j),a)) with
  | false => exact ⟨2,by decide,claim_port h j a hj 2 (by simp [activity,control,hu])⟩
  | true => exact ⟨1,by decide,claim_port h j a hj 1 (by simp [activity,control,hu])⟩

lemma from_hub (h : (input y).Stable (factorEdges y) f) (hc : Confined y f) (j : Fin (k+1))
    (hj : f (H b (v,j) 0)) : 2 ≤ #(groupPorts y b f v) := by
  obtain ⟨s,hs⟩ := left_leaf h hc _ hj
  obtain ⟨t,ht⟩ := right_leaf h hc _ hj
  obtain ⟨c,_,ha⟩ := paired h _ _ hs
  obtain ⟨d,_,hb⟩ := paired h _ _ ht
  exact one_lt_card.mpr ⟨_,ha,_,hb,fun he =>
    Bool.false_ne_true (congrArg (fun z => z.2.1) ((slots w).injective he))⟩

lemma from_leaf (h : (input y).Stable (factorEdges y) f) (hc : Confined y f) (j : Fin (k+1))
    (a) (hj : f (F b (v,j) a 0)) : 2 ≤ #(groupPorts y b f v) := by
  cases hu : y.val (.inl (root (v,j) a)) with
  | false => exact from_hub h hc _ ((passage h _ _ hu).mpr hj)
  | true =>
    have hs := claim_port h j a hj 0 (by simp [activity,control,hu])
    obtain ⟨c,hn,ht⟩ := paired h _ _ hj
    exact one_lt_card.mpr ⟨_,ht,_,hs,fun he =>
      hn (congrArg (fun z => z.2.2) ((slots w).injective he))⟩

end TspWeighted
