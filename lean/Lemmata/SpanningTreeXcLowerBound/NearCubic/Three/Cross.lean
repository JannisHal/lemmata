module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Triple

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Weighted pairs are used only across the cut of the exceptional
set D. Each such edge is spent at most once. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} {w : Draw (Role k t) F}
  {L M : Family V} {p q : Pos k t} {P θ : ℝ}
variable [NeZero k] {D X : Finset V} {g : Finset (Pos k t) → ℝ} {R u τ : ℝ}
def crossing (w : Draw (Role k t) F) (D : Finset V) (p : Pos k t) :=
  (inc p).filter (fun q => ¬ lab w (ends q) ⊆ D)

def spend (R : ℝ) (w : Draw (Role k t) F) (D : Finset V) (g : Finset (Pos k t) → ℝ) (p : Pos k t) :=
  if label w p ∈ D then ∑ q ∈ crossing w D p, wt R q * g (ends q) else 0

lemma spend_nn (hr : 1 ≤ R) (w : Draw (Role k t) F) (D : Finset V) (hg : ∀ J, 0 ≤ g J) (p : Pos k t) :
    0 ≤ spend R w D g p := by
  unfold spend
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (wt_pos hr _).le (hg _)
  · exact le_rfl

lemma spend_sum (hr : 1 ≤ R) (w : Draw (Role k t) F) (D : Finset V) (hg : ∀ J, 0 ≤ g J) :
    (∑ p, spend R w D g p) ≤ ∑ q ∈ edges k t, wt R q * g (ends q) := by
  let f := fun p q => if label w p ∈ D ∧ ¬lab w (ends q) ⊆ D then wt R q * g (ends q) else 0
  have he (p : Pos k t) : spend R w D g p = ∑ q ∈ inc p, f p q := by
    by_cases h : label w p ∈ D <;> simp [spend,crossing,h,f,sum_filter]
  simp_rw [he]
  rw [inc_sum f]
  apply sum_le_sum
  intro q _
  have hi : lab w (ends q) ⊆ D ↔ label w q ∈ D ∧ label w (parent q) ∈ D := by
    simp [lab,ends,insert_subset_iff]
  have hwg := mul_nonneg (wt_pos hr q).le (hg (ends q))
  by_cases hp : label w q ∈ D <;> by_cases hp' : label w (parent q) ∈ D <;>
    simp [f,hi,hp,hp',hwg]

lemma cross_bit (hp : label w p ∈ D) (hq : q ∈ crossing w D p) :
    ∃ t, label w t ∉ D ∧ ends q = insert t {p} := by
  obtain ⟨hh,ho⟩ := mem_filter.mp hq
  obtain ⟨_,hm⟩ := mem_filter.mp hh
  rcases mem_insert.mp hm with rfl | he
  · exact ⟨parent p,fun h => ho (by simp [lab,ends,insert_subset_iff,hp,h]),by rw [ends,pair_comm]⟩
  · rw [mem_singleton] at he
    subst p
    exact ⟨q,fun h => ho (by simp [lab,ends,insert_subset_iff,hp,h]),rfl⟩

lemma full_crossing (h : ¬∃ q ∈ inc p, lab w (ends q) ⊆ D) : crossing w D p = inc p :=
  filter_true_of_mem (fun q hq hh => h ⟨q,hq,hh⟩)

lemma cut_crossing (hw : Function.Injective (value w)) (hq : q ∈ inc p)
    (hd : D = lab w (ends q)) : crossing w D p = (inc p).erase q := by
  subst D
  ext u
  rw [crossing,mem_filter,mem_erase]
  constructor
  · exact fun ⟨hm,hn⟩ => ⟨fun h => hn (by rw [h]),hm⟩
  · rintro ⟨hne,hm⟩
    refine ⟨hm,fun hh => hne (ends_inj (mem_filter.mp hm).1 (mem_filter.mp hq).1 ?_)⟩
    exact fun i hi => (lab_mem hw _ _).mp (hh ((lab_mem hw _ _).mpr hi))

def factor (u : ℝ) : ℝ := 1+1/(50*u)
lemma factor_one (hu : 1 ≤ u) : 1 ≤ factor u :=
  le_add_of_nonneg_right (by have := zero_lt_one.trans_le hu; positivity)
lemma factor_nn (hu : 1 ≤ u) : 0 ≤ factor u := zero_le_one.trans (factor_one hu)

structure Comparison (L M : Family V) (w : Draw (Role k t) F) (D : Finset V)
    (g : Finset (Pos k t) → ℝ) (R u τ : ℝ) : Prop where
  regular : Regular L M w
  start : D ∈ L
  sub : D ⊆ core w
  ratio : 1 ≤ R
  fine : 1 ≤ u
  nn : ∀ J, 0 ≤ g J
  outside : ∀ p, label w p ∉ D → g {p} ≤ τ
  except : ∀ i j, special L i j w → g {x i j.castSucc} ≤ τ
  basic : ∀ p z, label w z ∉ D → g {p} ≤ (1+1/50)*g (insert z {p}) + τ
  coarse : ∀ p z, label w z ∉ D → Clear (core w) D (label w z) L →
    g {p} ≤ factor R*g (insert z {p}) + τ
  precise : ∀ p z, label w z ∉ D → Clear (core w) D (label w z) M →
    g {p} ≤ factor u*g (insert z {p}) + τ

lemma Comparison.skip (h : Comparison L M w D g R u τ) (hs : g {p} ≤ τ) :
    alpha R p*g {p} ≤ factor u*spend R w D g p + alpha R p*τ :=
  le_add_of_nonneg_of_le (mul_nonneg (factor_nn h.fine) (spend_nn h.ratio _ _ h.nn _))
    (mul_le_mul_of_nonneg_left hs (alpha_nn h.ratio p))

lemma Comparison.fine_cross (h : Comparison L M w D g R u τ)
    (hp : label w p ∈ D) (hq : q ∈ inc p) (hd : lab w (ends q) ⊆ D) {y : Pos k t}
    (hy : y ∈ crossing w D p) :
    g {p} ≤ factor u*g (ends y) + τ := by
  have he := h.regular.edge_eq (mem_filter.mp hq).1 h.start h.sub hd
  obtain ⟨z,hz,heq⟩ := cross_bit hp hy
  rw [heq]
  refine h.precise p z hz (h.regular.fine hq he hz ?_)
  apply nearby_contains w (mem_filter.mp hy).1
  exact mem_image_of_mem _ (by rw [heq]; exact mem_insert_self _ _)

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
