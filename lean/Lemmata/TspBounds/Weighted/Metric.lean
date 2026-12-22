module

public import Lemmata.TspBounds.Weighted.Decode
public import Lemmata.TspBounds.Weighted.Linked
public import Lemmata.TspBounds.Common.Weighted

@[expose] public section

namespace Lemmata.TspBounds

/-! Full integer shortest-path distances on the physical graph, on every
input string. All tours on an expensive input pay both copies' charges. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k n : ℕ} {w : Wiring (k+1) n}

def dist (w : Wiring (k+1) n) (t : Twists (k+1) n) :=
  (physical w t).distance fare

lemma fare_bounds (e : Edge k n) : 0 < fare e ∧ fare e ≤ 30 := by
  rcases e with ⟨i,r⟩|e
  · change 0 < length6 r ∧ length6 r ≤ 30
    unfold length6; split <;> decide
  · exact ⟨by exact Nat.succ_pos _,le_rfl⟩

variable [NeZero n]

lemma routes (hw : Connected w) (t : Twists (k+1) n) :
    Routes ((physical w t).links fare) :=
  Road.routes (linked hw t) (fun e => (fare_bounds e).1)

lemma metric (hw : Connected w) (t : Twists (k+1) n) : TspCount.Metric (dist w t) :=
  (routes hw t).metric

lemma direct (hw : Connected w) (t : Twists (k+1) n) (e : Edge k n) :
    dist w t ((physical w t).src e) ((physical w t).dst e) ≤ fare e :=
  Road.direct (routes hw t) e

theorem tour_cost (hw : Connected w) {t : Twists (k+1) n} (ht : expensive w t)
    (C : Tour (City (k+1) n)) :
    ((2*73*(9*(k+1)*n) + 2*(target*n) : ℕ) : ℝ) ≤ C.cost (dist w t) := by
  let : DecidableEq (Edge k n) := Classical.typeDecidableEq _
  obtain ⟨m,hm,he⟩ := expand_weighted (routes hw t) C
  exact le_trans (Nat.cast_le.mpr (walk_cost ht hm)) he.le

lemma within (hw : Connected w) (t : Twists (k+1) n) (i : Node (k+1) n)
    (r s : Fin 6) : dist w t (i,r) (i,s) ≤ 150 := by
  let g (j : Fin 6) := turn (lift t) (i,j)
  have he (j : Fin 6) : dist w t (g j) (g (j+1)) ≤ 15 := by
    refine le_trans (direct hw t (.inl (i,j))) ?_
    change (length6 j:ℝ) ≤ 15
    unfold length6; split <;> norm_num
  have ha (j : Fin 6) : dist w t (g 0) (g j) ≤ 15*j.val := by
    induction j using Fin.induction with
    | zero => rw [(metric hw t).self]; simp
    | succ j ih =>
      have hh : j.castSucc+1 = j.succ := by exact Fin.coeSucc_eq_succ
      refine le_trans ((metric hw t).triangle _ (g j.castSucc) _) ?_
      have hb := he j.castSucc
      rw [hh] at hb
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc] at *
      linarith
  have hb (j) : dist w t (g 0) (i,j) ≤ 75 := by
    let a := (flip (lift t i)).symm j
    have hu : (a.val:ℝ) ≤ 5 := by exact_mod_cast (show a.val ≤ 5 by omega)
    have hc : g a = (i,j) := by simp [a,g,turn]
    rw [← hc]
    linarith [ha a]
  refine le_trans ((metric hw t).triangle _ (g 0) _) ?_
  rw [(metric hw t).symm (i,r)]
  linarith [hb r,hb s]

lemma across (hw : Connected w) (s t : Twists (k+1) n) (e : Edge k n) :
    dist w t ((physical w s).src e) ((physical w s).dst e) ≤ 150 := by
  cases e with
  | inl p => exact within hw t p.1 _ _
  | inr e =>
    exact le_trans (direct hw t (.inr e)) (by change ((30:ℕ):ℝ) ≤ 150; norm_num)

end TspWeighted
