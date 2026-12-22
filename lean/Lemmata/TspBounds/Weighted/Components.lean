module

public import Lemmata.TspBounds.Weighted.Dense

@[expose] public section

namespace Lemmata.TspBounds

/-! A crossing cycle consumes at least two of the 6n inter-copy links.
All other cycles are bounded by the two projections to dense row sets. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
open scoped Classical
variable {k n K : ℕ} {w : Wiring (k+1) n} {y : Clean w}

def crosses (y : Clean w) (C : Finset (City (k+1) n)) :=
  univ.filter fun p : Loose n => 0 < chosen w y.val (loose k p.1 p.2) ∧
    piece y C (rim k false p.1 p.2)

def crossing (y : Clean w) := (classes y).filter fun C => ¬ Confined y (piece y C)

lemma loose_two {C} (h : ¬ Confined y (piece y C)) : 2 ≤ #(crosses y C) := by
  let f (x : City (k+1) n) := piece y C x ∧ x.1.1 = false
  let R := input y
  let q := factorEdges y
  have he (v : Name n) (a : Bool) (hp : 0 < chosen w y.val (loose k v a)) :
      piece y C (rim k false v a) ↔ piece y C (rim k true v a) :=
    wire_stable (piece_stable _) (loose k v a) hp
  unfold Confined at h
  push Not at h
  obtain ⟨b,v,a,hb,ha,_⟩ := h
  have hu : piece y C (rim k false v a) := by cases b; exact hb; exact (he _ _ ha).mpr hb
  have hz : (v,a) ∈ crosses y C := mem_filter.mpr ⟨mem_univ _,ha,hu⟩
  by_contra hn
  have hone : q (.inr (loose k v a)) = 1 := by
    change (y.val (.inl (v,if a then Fin.last (k+1) else 0))).toNat = 1
    change 0 < (y.val (.inl (v,if a then Fin.last (k+1) else 0))).toNat at ha
    cases hu : y.val (.inl (v,if a then Fin.last (k+1) else 0)) <;> simp [hu] at ha ⊢
  have hev (x) : Even (R.deg q x) := by rw [show R.deg q x = 2 from factor_degree y x]; decide
  have hf : f (rim k false v a) ↔ f (rim k true v a) := by
    refine no_single (G := R) hev f (.inr (loose k v a)) hone ?_
    intro e hn' hp
    have hc : piece y C (R.src e) ↔ piece y C (R.dst e) := piece_stable _ e hp
    refine Iff.trans (and_congr_left' hc) ?_
    by_cases hd : piece y C (R.dst e)
    · refine and_congr_right' ?_
      rcases e with e|(e|⟨u,i⟩|e|e)
      · rfl
      · rfl
      · have hu' : (u,i) ∈ crosses y C := mem_filter.mpr ⟨mem_univ _,hp,hc.mpr hd⟩
        have hui := card_le_one.mp (show #(crosses y C) ≤ 1 by omega) _ hu' _ hz
        exact (hn' (congrArg (fun z : Loose n => Sum.inr (loose k z.1 z.2)) hui)).elim
      · rfl
      · rfl
    · simp [f,hd]
  have h₀ : (rim k false v a).1.1 = false := by cases a <;> rfl
  have h₁ : (rim k true v a).1.1 = true := by cases a <;> rfl
  exact Bool.false_ne_true ((hf.mp ⟨hu,h₀⟩).2.symm.trans h₁)

lemma crossing_bound (y : Clean w) : #(crossing y) ≤ 3*n := by
  let S (C : ↥(crossing y)) := crosses y C.val
  have hh (C : ↥(crossing y)) : 2 ≤ #(S C) := loose_two (mem_filter.mp C.property).2
  have hd (C D : ↥(crossing y)) (p) (hp : p ∈ S C) (hq : p ∈ S D) : C = D :=
    Subtype.ext ((mem_filter.mp hp).2.2.symm.trans (mem_filter.mp hq).2.2)
  have he : 2 * #(crossing y) ≤ 3*n*2 := calc
    _ = ∑ _C : ↥(crossing y), 2 := by simp [mul_comm]
    _ ≤ ∑ C, #(S C) := sum_le_sum fun C _ => hh C
    _ ≤ Fintype.card (Loose n) := sum_disjoint S hd
    _ = _ := by rw [Fintype.card_prod,name_card,Fintype.card_bool]
  omega

lemma pieces (y : Clean w) :
    #(classes y) ≤ #(crossing y) + #(internal y false) + #(internal y true) := by
  have hs : classes y ⊆ crossing y ∪ internal y false ∪ internal y true := by
    intro C hc
    by_cases hh : Confined y (piece y C)
    · obtain ⟨x,_,hx⟩ := mem_image.mp hc
      have ha : C ∈ internal y x.1.1 :=
        mem_filter.mpr ⟨hc,hh,has_row (piece_stable _) hh x hx⟩
      cases hb : x.1.1
      · rw [hb] at ha
        exact mem_union_left _ (mem_union_right _ ha)
      · rw [hb] at ha
        exact mem_union_right _ ha
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc,hh⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem cycle_bound (y : Clean w) (hk : K ≤ Fintype.card (Name n)) :
    (K:ℝ) * #(classes y) ≤ K * (3*(n:ℝ)) +
      2 * (6*(k+1:ℝ)*n + K * small (label w) K) := by
  have hh : (#(classes y):ℝ) ≤ 3*(n:ℝ) + #(internal y false) + #(internal y true) :=
    by exact_mod_cast ((pieces y).trans (Nat.add_le_add_right
      (Nat.add_le_add_right (crossing_bound y) _) _))
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) K),
    internal_bound y false hk,internal_bound y true hk]

end TspWeighted
