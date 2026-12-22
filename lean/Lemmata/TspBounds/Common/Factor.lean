module

public import Lemmata.TspBounds.Common.Road
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

namespace Lemmata.TspBounds

/-! Orient a spanning two-factor by matching vertices to edge copies.
This works for parallel edges and even for loops. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E : Type} {G : Road V E} {m : E → ℕ}

abbrev Copy (m : E → ℕ) := Σ e, Fin (m e)

structure Orientation (G : Road V E) (m : E → ℕ) where
  visit : Equiv.Perm V
  send : V ≃ Copy m
  edge : ∀ x, G.Touches (send x).1 x (visit x)

namespace Orientation

variable (p : G.Orientation m)

lemma follows (x : V) : ∃ e, 0 < m e ∧ G.Touches e x (p.visit x) :=
  ⟨_,(p.send x).2.pos,p.edge x⟩

lemma stable (f : V → Prop) (h : ∀ x, f (p.visit x) ↔ f x) : G.Stable m f := by
  intro e he
  let c : Copy m := ⟨e,0,he⟩
  have ht := p.edge (p.send.symm c)
  rw [p.send.apply_symm_apply] at ht
  change G.Touches e _ _ at ht
  rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
  · exact (h _).symm
  · exact h _

def tour (h : G.Linked m) : Tour V where
  visit := p.visit
  single := fun f hf => h f (p.stable f hf)

lemma cost [Fintype V] [Fintype E] (h : G.Linked m)
    (D : V → V → ℝ) (hs : ∀ x y, D x y = D y x) :
    (p.tour h).cost D = G.sumCost m D := by
  let f := fun c : Copy m => D (G.src c.1) (G.dst c.1)
  calc
    _ = ∑ x, f (p.send x) := by
      apply sum_congr rfl
      intro x _
      change D x (p.visit x) = D _ _
      rcases p.edge x with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
      exact hs _ _
    _ = ∑ c, f c := p.send.sum_comp f
    _ = _ := by simp [Fintype.sum_sigma,f,sumCost]

end Orientation

variable [DecidableEq V] [Fintype E] [Fintype V]

lemma orient (h : ∀ v, G.deg m v = 2) : Nonempty (G.Orientation m) := by
  classical
  have hcard : Fintype.card V = Fintype.card (Copy m) := by
    have hh := G.sum_deg m
    simp [h] at hh
    simp only [Copy,Fintype.card_sigma,Fintype.card_fin]
    omega
  have hdeg (v : V) : ∑ c : Copy m, G.inc c.1 v = 2 := by
    simp [Copy,Fintype.sum_sigma,← h v,deg]
  let t (v : V) := univ.filter (fun c : Copy m => 0 < G.inc c.1 v)
  have hall (S : Finset V) : S.card ≤ (S.biUnion t).card := by
    let T := S.biUnion t
    have hs (v : V) (hv : v ∈ S) : ∑ c ∈ T, G.inc c.1 v = 2 := by
      refine (sum_subset (subset_univ T) ?_).trans (hdeg v)
      intro c _ hct
      exact Nat.eq_zero_of_not_pos fun hc =>
        hct (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hc⟩⟩)
    have ht (c : Copy m) : ∑ v ∈ S, G.inc c.1 v ≤ 2 := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; omega)).trans ?_
      simp [inc,mark,sum_add_distrib]
    have aux : S.card * 2 ≤ T.card * 2 := calc
      _ = ∑ v ∈ S, ∑ c ∈ T, G.inc c.1 v := (sum_const_nat hs).symm
      _ = ∑ c ∈ T, ∑ v ∈ S, G.inc c.1 v := sum_comm
      _ ≤ ∑ _ ∈ T, (2:ℕ) := sum_le_sum fun c _ => ht c
      _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right aux (by decide)
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,hcard⟩)
  have touch (x : V) : ∃ y, G.Touches (e x).1 x y := by
    have hp : 0 < G.inc (e x).1 x := (mem_filter.mp (ht x)).2
    by_cases ha : G.src (e x).1 = x
    · exact ⟨_,.inl ⟨ha,rfl⟩⟩
    have hb : G.dst (e x).1 = x := by
      by_contra hb
      simp [inc,mark,Ne.symm ha,Ne.symm hb] at hp
    exact ⟨_,.inr ⟨rfl,hb⟩⟩
  choose r hr using touch
  have onto : Function.Surjective r := by
    intro v
    by_contra! hmiss
    have hs : ∑ x, G.inc (e x).1 v = 2 :=
      (e.sum_comp fun c => G.inc c.1 v).trans (hdeg v)
    have he (x : V) : G.inc (e x).1 v = mark v x := by
      rcases hr x with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [inc,ha,hb,mark,(hmiss x).symm]
    simp [he,mark] at hs
  exact ⟨⟨Equiv.ofBijective r (Finite.surjective_iff_bijective.mp onto),e,hr⟩⟩

end TspCount.Road
