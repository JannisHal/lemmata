module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Roles

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Local and total incidence counts in the tree on interior positions. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} [NeZero k] {p q : Pos k t} {J : Finset (Pos k t)}

lemma inc_c (t : ℕ) (i : Fin k) : inc (c t i) ⊆ {c t i,c t (nextC i),topX t i} := by
  intro q hq
  obtain ⟨he,hm⟩ := mem_filter.mp hq
  rcases mem_insert.mp hm with h | h
  · exact mem_insert.mpr (Or.inl h.symm)
  have hp := mem_singleton.mp h
  rcases q with j | ⟨j,l⟩
  · have hi : i = back j := Sum.inl.inj hp
    have hj : j ≠ 0 := by simpa [center,c] using he
    have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have h₁ : i.val+1 = j.val := by rw [hi,back]; dsimp; omega
    have h₂ : nextC i = j := by
      unfold nextC
      rw [dite_eq_left (show i.val+1 < k by omega)]
      exact Fin.ext h₁
    exact mem_insert_of_mem (mem_insert.mpr (Or.inl (by rw [h₂])))
  · change c t i = parent (x j l) at hp
    cases l using Fin.lastCases with
    | last =>
      rw [parent_topX] at hp
      obtain rfl := Sum.inl.inj hp
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    | cast l =>
      rw [parent_x] at hp
      contradiction

lemma inc_tip (t : ℕ) (i : Fin k) : inc (tip t i) = {tip t i} := by
  ext u
  rw [inc,mem_filter,mem_singleton]
  constructor
  · rintro ⟨_,hm⟩
    rcases mem_insert.mp hm with h | h
    · exact h.symm
    have he := mem_singleton.mp h
    rcases u with j | ⟨j,l⟩
    · contradiction
    · change tip t i = parent (x j l) at he
      cases l using Fin.lastCases with
      | last => rw [parent_topX] at he; contradiction
      | cast l => rw [parent_x] at he; exact (Fin.succ_ne_zero l (congrArg Prod.snd
          (Sum.inr.inj he.symm))).elim
  · rintro rfl
    exact ⟨x_edge _ _,mem_insert_self _ _⟩

lemma inc_succ (i : Fin k) (h : Fin t) :
    inc (x i h.succ) = {x i h.succ,x i h.castSucc} := by
  ext u
  rw [inc,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,hm⟩
    rcases mem_insert.mp hm with h | h
    · exact Or.inl h.symm
    right
    have he := mem_singleton.mp h
    rcases u with j | ⟨j,l⟩
    · contradiction
    · change x i _ = parent (x j l) at he
      cases l using Fin.lastCases with
      | last => rw [parent_topX] at he; contradiction
      | cast l =>
        rw [parent_x] at he
        simp only [x,Sum.inr.injEq,Prod.mk.injEq,Fin.succ_inj] at he
        obtain ⟨rfl,rfl⟩ := he
        rfl
  · rintro (rfl|rfl)
    · exact ⟨x_edge _ _,mem_insert_self _ _⟩
    · exact ⟨x_edge _ _,mem_insert_of_mem (by rw [parent_x,mem_singleton])⟩

lemma inc_small (p : Pos k t) : (inc p).card ≤ 3 := by
  rcases p with i | ⟨i,h⟩
  · refine (card_le_card (inc_c t i)).trans ((card_insert_le _ _).trans ?_)
    simp [c,topX,x]
  · change (inc (x i h)).card ≤ 3
    cases h using Fin.cases with
    | zero => simp [inc_tip]
    | succ j => simp [inc_succ,x,Ne.symm (js_ne j)]

def coeff (p : Pos k t) := ((inc p).card:ℝ) + test (Tip p) - 1

@[simp] lemma coeff_x (i : Fin k) (h : Fin (t+1)) : coeff (x i h) = 1 := by
  cases h using Fin.cases with
  | zero => simp [coeff,inc_tip,test]
  | succ j => norm_num [coeff,inc_succ,test,x,Ne.symm (js_ne j)]

lemma coeff_nn (p : Pos k t) : 0 ≤ coeff p := by
  have hv : 1 ≤ ((inc p).card:ℝ) := by exact_mod_cast card_pos.mpr (inc_nonempty p)
  unfold coeff
  linarith [test_nn (Tip p)]

lemma coeff_le (p : Pos k t) : coeff p ≤ 3 := by
  have hv : ((inc p).card:ℝ) ≤ 3 := by exact_mod_cast inc_small p
  unfold coeff
  linarith [test_le (Tip p)]

lemma inc_sum (f : Pos k t → Pos k t → ℝ) :
    (∑ p, ∑ q ∈ inc p, f p q) =
      ∑ q ∈ edges k t, (f q q + f (parent q) q) := by
  simp only [inc,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,ends,
    sum_insert (by simpa using distinct hq),sum_singleton]

lemma sum_tip (k t : ℕ) [NeZero k] : (∑ p : Pos k t, test (Tip p)) = k := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [test,Tip,x,tip]

lemma card_edges_real (k t : ℕ) [NeZero k] :
    ((edges k t).card:ℝ) = (t+2)*k-1 := by
  have hk : 0 < k := NeZero.pos k
  have hh : 1 ≤ (t+2)*k := Nat.mul_pos (by omega) hk
  rw [edges_card,Nat.cast_sub hh]
  simp

lemma degree_sum (k t : ℕ) [NeZero k] :
    (∑ p : Pos k t, ((inc p).card:ℝ)) = 2*((t+2)*k-1) := by
  have hh := inc_sum (k := k) (t := t) (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_edges_real] at hh
  linarith

lemma coeff_sum (k t : ℕ) [NeZero k] : (∑ p : Pos k t, coeff p) = (t+3)*k-2 := by
  unfold coeff
  rw [sum_sub_distrib,sum_add_distrib,degree_sum,sum_tip,sum_const,nsmul_eq_mul,card_univ,
    card_interior,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
