module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.XC
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Packing and hitting tight rows in a single anchor tree. Root each anchor
arbitrarily and look at the shallowest vertex of each tight row. Choosing
a row with deepest such vertex gives a hitting point for all intersecting
rows. The proof uses the real-valued Lemmata subtour slack.
-/
namespace BranchingAnchor
open Finset Filter Real SimpleGraph BranchingScale BranchingFinite BranchingGraph
open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit
open scoped Classical
noncomputable section
variable {n s k m r : ℕ} {S U H X : Finset (Fin n)} {L l : ℝ}

def depth (T : Tree n) (a v : Fin n) := (rootWalk T a v).length

lemma depth_decreases (T : Tree n) (a v : Fin n) (hv : v ≠ a) :
    depth T a (parent T a v) < depth T a v := by
  rw [depth,depth,parent,ite_eq_right hv]
  have he : rootWalk T a (rootWalk T a v).penultimate = (rootWalk T a v).dropLast :=
    (T.property.existsUnique_path _ _).unique (rootWalk_isPath _ _ _)
      (rootWalk_isPath T a v).dropLast
  rw [he]
  have hh := Walk.length_dropLast_add_one
    (Walk.not_nil_of_ne (p := rootWalk T a v) hv.symm)
  omega

structure Top (T : Tree n) (a : Fin n) (S : Finset (Fin n)) (x : Fin n) : Prop where
  mem : x ∈ S
  min : ∀ v ∈ S, depth T a x ≤ depth T a v
  step : ∀ v ∈ S, v ≠ x → parent T a v ∈ S ∧ depth T a (parent T a v) < depth T a v

lemma exists_top (T : Tree n) (a : Fin n) (hs : S.Nonempty) (hz : subtourSlack T S = 0) :
    ∃ x, Top T a S x := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image S (depth T a) hs
  let E := (S.erase a).filter (fun v => parent T a v ∈ S)
  have he : E ⊆ S.erase x := by
    intro v hv
    obtain ⟨hva,hp⟩ := mem_filter.mp hv
    obtain ⟨ha,hv'⟩ := mem_erase.mp hva
    exact mem_erase.mpr ⟨by
      rintro rfl
      exact (depth_decreases T a v ha).not_ge (hmin _ hp),hv'⟩
  have hec : E.card + 1 = S.card := by
    rw [subtourSlack,internal_edges_eq_parents T S a,sum_boole] at hz
    change (S.card:ℝ)-1-(E.card:ℝ) = 0 at hz
    exact_mod_cast (by linarith : (E.card:ℝ)+1 = S.card)
  have heq := eq_of_subset_of_card_le he (by have := card_erase_add_one hx; omega)
  refine ⟨x,hx,hmin,?_⟩
  intro v hv hn
  have hE : v ∈ E := heq.symm ▸ mem_erase.mpr ⟨hn,hv⟩
  have hm := mem_filter.mp hE
  exact ⟨hm.2,depth_decreases T a v (mem_erase.mp hm.1).1⟩

lemma meet {T : Tree n} {a x y : Fin n} (hx : Top T a S x) (hy : Top T a U y)
    (hdepth : depth T a y ≤ depth T a x) (h : ¬Disjoint S U) : x ∈ U := by
  obtain ⟨v,hv,hu⟩ := not_disjoint_iff.mp h
  obtain ⟨z,hz,hmin⟩ := exists_min_image (S ∩ U) (depth T a) ⟨v,mem_inter.mpr ⟨hv,hu⟩⟩
  obtain ⟨hzs,hzu⟩ := mem_inter.mp hz
  by_cases hzx : z = x
  · exact hzx ▸ hzu
  obtain ⟨hps,hp⟩ := hx.step z hzs hzx
  have hzy : z ≠ y := by
    rintro rfl
    exact hp.not_ge (hdepth.trans (hx.min _ hps))
  exact (hp.not_ge (hmin _ (mem_inter.mpr ⟨hps,(hy.step z hzu hzy).1⟩))).elim

theorem separator (T : Tree n) (a : Fin n) (hs : 0 < s) (X : Finset (Fin n)) :
    ∃ D : Finset (Fin n), D.card*s ≤ X.card ∧
      ∀ S ⊆ X, S.card = s → subtourSlack T S = 0 → ¬Disjoint S D := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    let B := (X.powersetCard s).filter (fun S => subtourSlack T S = 0)
    have top : ∀ S ∈ B, ∃ x, Top T a S x := by
      intro S hS
      obtain ⟨hm,hz⟩ := mem_filter.mp hS
      have he := (mem_powersetCard.mp hm).2
      exact exists_top T a (card_pos.mp (by omega)) hz
    let _ : Nonempty (Fin n) := ⟨a⟩
    choose! f hf using top
    by_cases hn : B.Nonempty
    · obtain ⟨U,hU,hmax⟩ := exists_max_image B (fun S => depth T a (f S)) hn
      obtain ⟨hux,hu⟩ := mem_powersetCard.mp (mem_filter.mp hU).1
      obtain ⟨D,hD,hsep⟩ := ih (X \ U)
        (sdiff_ssubset hux (card_pos.mp (by omega)))
      refine ⟨insert (f U) D,?_,?_⟩
      · have hc := card_sdiff_add_card_eq_card hux
        refine (Nat.mul_le_mul_right _ (card_insert_le (f U) D)).trans ?_
        rw [Nat.add_mul,one_mul]
        omega
      · intro S hx hc hz
        by_cases hh : Disjoint U S
        · have hlo : S ⊆ X \ U :=
            fun _ hv => mem_sdiff.mpr ⟨hx hv,disjoint_right.mp hh hv⟩
          exact fun hd => hsep S hlo hc hz (hd.mono_right (subset_insert _ _))
        · have hS : S ∈ B := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hx,hc⟩,hz⟩
          exact not_disjoint_iff.mpr ⟨f U,meet (hf U hU) (hf S hS) (hmax S hS) hh,mem_insert_self _ _⟩
    · exact ⟨∅,by simp,fun S hx hc hz => (hn ⟨S,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hx,hc⟩,hz⟩⟩).elim⟩

theorem reserve (hs : 0 < s) (hn : 0 < n) (hm : 4*m ≤ s) (A : Fin m → Tree n) :
    ∃ H : Finset (Fin n), 3*n ≤ 4*H.card ∧
      ∀ S ⊆ H, S.card = s → ∀ j, subtourSlack (A j) S ≠ 0 := by
  choose D hd hh using fun j => separator (A j) ⟨0,hn⟩ hs univ
  let Z := univ.biUnion D
  have hz : Z.card*s ≤ m*n := by
    refine (Nat.mul_le_mul_right s (card_biUnion_le (s := univ) (t := D))).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (fun i _ => hd i)).trans ?_
    simp
  have h4 : 4*Z.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hs
    calc
      _ = 4*(Z.card*s) := by ring
      _ ≤ 4*(m*n) := Nat.mul_le_mul_left 4 hz
      _ = (4*m)*n := by ring
      _ ≤ s*n := Nat.mul_le_mul_right n hm
      _ = n*s := mul_comm _ _
  refine ⟨univ \ Z,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  · intro S hS hc i he
    obtain ⟨z,hs',hz'⟩ := not_disjoint_iff.mp (hh i S (subset_univ _) hc he)
    exact (mem_sdiff.mp (hS hs')).2 (mem_biUnion.mpr ⟨i,mem_univ i,hz'⟩)

abbrev Survives (s : ℕ) (A : Fin m → Tree n) :=
  {S : Finset (Fin n) // S.card = s ∧ ∀ i, subtourSlack (A i) S ≠ 0}

def residual (s : ℕ) (A : Fin m → Tree n) (S : Survives s A) (T : Tree n) :=
  subtourSlack T S.val

lemma restrict (A : Fin m → Tree n)
    (hH : ∀ S ⊆ H, S.card = s → ∀ j, subtourSlack (A j) S ≠ 0)
    (F : NonnegativeFactorization (residual s A) r) :
    Represents H s k r := by
  let row := fun i (S : Finset (Fin n)) =>
    if h : S.card = s ∧ ∀ j, subtourSlack (A j) S ≠ 0 then F.left i ⟨S,h⟩ else 0
  refine ⟨row,fun i T => F.right i (tree T),?_,fun i T => F.right_nonneg _ _,?_⟩
  · intro i S _
    unfold row
    split
    · exact F.left_nonneg _ _
    · exact le_rfl
  · intro S hS t
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    have h : S.card = s ∧ ∀ j, subtourSlack (A j) S ≠ 0 := ⟨hc,hH S hs hc⟩
    rw [← actual_slack]
    change residual s A ⟨S,h⟩ (tree t) = _
    rw [F.reconstruct]
    apply sum_congr rfl
    intro i _
    unfold row
    rw [dite_eq_left h]

/-- Keep every tree column. The adversary can select any list of up to
s/4 actual trees and delete every size-s row tight on any listed tree. -/
theorem residual_rank : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 4*m ≤ layerSize n →
    ∀ A : Fin m → Tree n, (BranchingXC.lowerBound n : ℕ∞) ≤
      nonnegativeRank (residual (layerSize n) A) := by
  filter_upwards [eventually_scale,eventually_gt_atTop 0] with n c hn
  intro m hm A
  obtain ⟨H,hh,hs⟩ := reserve (by have := c.fits; omega) hn hm A
  apply le_nonnegativeRank
  intro r F
  have h := c.obstruction (Fintype.card_fin _) H hh (restrict A hs F)
  have hp : 0 ≤ target n (log n) := by have := c.Lp; unfold target; positivity
  have hr : ⌊target n (log n)⌋₊ < r := (Nat.floor_lt hp).mpr h
  exact_mod_cast (show BranchingXC.lowerBound n ≤ r from hr)

/-- In particular the statement withstands every fixed constant times log n. -/
theorem logarithmic_anchors (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    (m:ℝ) ≤ C*log n → ∀ A : Fin m → Tree n,
    (BranchingXC.lowerBound n : ℕ∞) ≤ nonnegativeRank (residual (layerSize n) A) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_scale,residual_rank,ht.eventually (eventually_ge_atTop C)]
    with n c hr hc
  intro m hm
  apply hr
  have hs := c.sdom (x := 4) (by norm_num) (by decide : 2 ≤ 17)
  have hu := mul_le_mul_of_nonneg_right hc c.Lp.le
  exact_mod_cast (by linarith : 4*(m:ℝ) ≤ layerSize n)

end
end BranchingAnchor

end Lemmata.SpanningTreeXcLowerBound
