module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Pool
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Lists

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Three stages with fixed precision generate the strong sets. An extra
step for every strong set uses finer precision, without iterating it.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
open BranchingLists BranchingMoment
variable {q : ℕ} {τ w u t : ℝ} {F I D X Y Z : Finset V}
  {f : Finset V → ℝ}

def strong (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ : ℝ) :=
  listed G f d τ 1 1

def extra (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ w u : ℝ) :=
  let L := strong G f d τ
  L ∪ (L.filter (fun D => D.card ≤ 3)).biUnion (kids G f d τ w (u/w))

def price (u : ℝ) := (rate 1 1)^3 * (1+8*(16*(1000*u)^2))

lemma extra_bill (G : Finset V) (u : ℝ) (hq : 0 < q) (hw : 0 < w) (hw' : w ≤ 1)
    (hf : ∀ W, 0 ≤ f W) (hf' : ∀ W, f W ≤ 1)
    (hτ : (2:ℝ)^d * (1/4)^q ≤ τ) :
    bill (extra G f d τ w u) (theta q w) ≤ price u := by
  have ht := (theta_pos hq hw).le
  let L := strong G f d τ
  have hb : bill L (theta q w) ≤ (rate 1 1)^3 := by
    have hv := (bills G 1 hq zero_lt_one hf hf' hτ).2
    rw [one_pow, ← pow_succ] at hv
    refine le_trans ?_ hv
    exact sum_le_sum fun _ _ => pow_le_pow_left₀ ht (by
      unfold theta
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hw' _) (by unfold rho; positivity)) _
  let L' := L.filter (fun D => D.card ≤ 3)
  have hs : ∀ D ∈ L', bill (kids G f d τ w (u/w) D) (theta q w) ≤
      (theta q w)^D.card * (8 * (16*(1000*u)^2)) := by
    intro D hD
    refine (bill_bi _ _ ht).trans ?_
    have he := sum_le_sum (s := D.powerset) (fun Y _ =>
      bill_extend (G := G) (m := u/w) D hq hw (masked_nn D Y hf) (masked_le D Y hf') hτ)
    rw [sum_const, nsmul_eq_mul, card_powerset, mul_assoc 1000,div_mul_cancel₀ _ hw.ne'] at he
    refine he.trans ?_
    have h8 : ((2^D.card:ℕ):ℝ) ≤ 8 := by
      exact_mod_cast (show (2:ℕ)^D.card ≤ 2^3 from pow_le_pow_right₀ (by decide) (mem_filter.mp hD).2)
    rw [mul_left_comm ((2^D.card:ℕ):ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (by positivity)) (by positivity)
  refine (bill_union _ _ ht).trans ?_
  have hh := (bill_bi L' (kids G f d τ w (u/w)) ht).trans (sum_le_sum hs)
  rw [← sum_mul] at hh
  rw [price,mul_add,mul_one]
  exact add_le_add hb (hh.trans (mul_le_mul_of_nonneg_right
     ((bill_mono (F := L') ht (filter_subset _ L)).trans hb) (by positivity)))

def Covers (I X : Finset V) (L : Family V) :=
  X.card ≤ 3 ∧ ∀ E ∈ L, E ⊆ I → E ⊆ X

lemma strong_sub : strong G f d τ ⊆ extra G f d τ w u := subset_union_left

lemma strong_choice (I : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ : ℝ) (G : Finset V) :
    ∃ D ∈ strong G f d τ, D ⊆ I ∧
      ∀ E ∈ strong G f d τ, E ⊆ I → E.card ≤ D.card := by
  let L := (strong G f d τ).filter (· ⊆ I)
  have he : (∅ : Finset V) ∈ L :=
    mem_filter.mpr ⟨old (old (old (mem_singleton_self _))),empty_subset I⟩
  obtain ⟨D,hd,hm⟩ := exists_max_image L card ⟨∅,he⟩
  exact ⟨D,(mem_filter.mp hd).1,(mem_filter.mp hd).2,fun _ h hs => hm _ (mem_filter.mpr ⟨h,hs⟩)⟩

variable {J : Finset V}

lemma add_child (hw : 0 < w) (hdi : J ⊆ G \ D) (hne : J ≠ ∅)
    (hy : τ < (2:ℝ)^d * mean G (masked D Y f))
    (hbig : mean G (masked D Y f) * w^J.card <
      1000*u * |fourier G (masked D Y f) J|) :
    D ∪ J ∈ kids G f d τ w (u/w) D := by
  have hsg : J ∈ sig G D (masked D Y f) w (u/w) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr hdi,hne,?_⟩
    rwa [mul_assoc 1000,div_mul_cancel₀ _ hw.ne']
  refine mem_biUnion.mpr ⟨Y ∩ D,mem_powerset.mpr inter_subset_right,?_⟩
  have heq : masked D (Y ∩ D) f = masked D Y f := by
    funext W
    simp [masked, inter_assoc]
  rw [heq,extend,ite_eq_left hy]
  exact mem_biUnion.mpr ⟨J,hsg,mem_singleton_self _⟩

lemma add_extra (hw : 0 < w) (hD : D ∈ strong G f d τ) (hs : D.card ≤ 3)
    (hdi : J ⊆ G \ D) (hne : J ≠ ∅)
    (hy : τ < (2:ℝ)^d * mean G (masked D Y f))
    (hbig : mean G (masked D Y f) * w^J.card <
      1000*u * |fourier G (masked D Y f) J|) :
    D ∪ J ∈ extra G f d τ w u :=
  mem_union_right _ (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,hs⟩,add_child hw hdi hne hy hbig⟩)

structure Chosen (G I X D : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ w u : ℝ) : Prop where
  ground : I ⊆ G
  core : I.card = d
  cover : Covers I X (extra G f d τ w u)
  init : D ∈ strong G f d τ
  sub : D ⊆ I
  most : ∀ E ∈ strong G f d τ, E ⊆ I → E.card ≤ D.card

lemma Chosen.size (h : Chosen G I X D f d τ w u) : D.card ≤ 3 :=
  (card_le_card (h.cover.2 D (strong_sub h.init) h.sub)).trans h.cover.1

lemma Chosen.fourier_small (h : Chosen G I X D f d τ w u)
    (hw : 0 < w) (ht : 1 ≤ t) (htu : t ≤ u) (hf : ∀ W, 0 ≤ f W)
    (hj : J ⊆ I \ D) (hne : J ≠ ∅)
    (hy : τ < (2:ℝ)^d * mean G (masked D Y f))
    (hallow : t = 1 ∨ D ∪ J ∉ extra G f d τ 1 u) :
    1000*t * |fourier G (masked D Y f) J| ≤
      mean G (masked D Y f) * (w^J.card + if J ∈ X.powerset then 1 else 0) := by
  have hsub := (subset_sdiff.mp hj).1
  have hdis := (subset_sdiff.mp hj).2
  have hjg := subset_sdiff.mpr ⟨hsub.trans h.ground,hdis⟩
  have hu := union_subset h.sub hsub
  have hn := mean_nn G (masked_nn D Y hf)
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htu (by norm_num : (0:ℝ) ≤ 1000))
    (abs_nonneg (fourier G (masked D Y f) J))
  by_cases ha : 1000*t * |fourier G (masked D Y f) J| ≤ mean G (masked D Y f) * w^J.card
  · exact ha.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by split <;> norm_num)) hn)
  have hh := h.cover.2 _ (add_extra hw h.init h.size hjg hne hy
    ((lt_of_not_ge ha).trans_le hr)) hu
  rw [ite_eq_left (mem_powerset.mpr (subset_union_right.trans hh))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (pow_nonneg hw.le J.card)) hn)
  rw [mul_one]
  by_contra! hbig
  rcases hallow with rfl | hh'
  · have hs := (card_le_card hh).trans h.cover.1
    rw [card_union_of_disjoint hdis.symm] at hs
    have hjp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    have hkid := add_child (u := 1) zero_lt_one hjg hne hy (by simpa using hbig)
    have he : D ∪ J ∈ strong G f d τ :=
      processed h.init (by omega) (by simpa [precision] using hkid)
    have hem := h.most _ he hu
    rw [card_union_of_disjoint hdis.symm] at hem
    omega
  · apply hh'
    apply add_extra zero_lt_one h.init h.size hjg hne hy
    simpa using hbig.trans_le hr

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
