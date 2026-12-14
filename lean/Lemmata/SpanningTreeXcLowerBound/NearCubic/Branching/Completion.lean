module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Spread
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Finite check of completion-set extraction for the branching argument.
A biased Bernoulli atom has weight p^|W| (1-p)^|G-W|.
All counts are over ordinary finite sets.
-/

namespace BranchingCompletion
open BranchingSpread Finset
noncomputable section
variable {V : Type} [DecidableEq V] {G D U : Finset V}
variable {B : Finset (Finset V)} {t z γ : ℝ}

/-- Conditioning costs a factor t per required label. The factor on the
other block U is the probability generating function of its intersection. -/
lemma tilted (hd : D ⊆ G) (hu : U ⊆ G) (hdu : Disjoint D U) (t z : ℝ) :
    (∑ W ∈ G.powerset, if D ⊆ W then
      weight G t W * (1-z)^(W ∩ U).card else 0) =
    t^D.card * (1-t*z)^U.card := by
  let f := fun v => t * (if v ∈ U then 1-z else 1)
  let g := fun v => if v ∈ D then 0 else 1-t
  have hf : ∀ v, f v + g v =
      (if v ∈ D then t else 1)*(if v ∈ U then 1-t*z else 1) := by
    intro v
    by_cases hv : v ∈ D
    · simp [f,g,hv,disjoint_left.mp hdu hv]
    · by_cases hu' : v ∈ U <;> simp [f,g,hv,hu']
      ring
  trans ∏ v ∈ G, (f v + g v)
  · rw [prod_add]
    apply sum_congr rfl
    intro W _
    have hprod : (∏ i ∈ W, f i) = t^W.card * (1-z)^(W ∩ U).card := by
      unfold f
      rw [prod_mul_distrib, prod_ite_mem, prod_const, prod_const]
    rw [hprod]
    split
    next hW =>
      have hout : (∏ i ∈ G \ W, g i) = (1-t)^(G \ W).card := by
        rw [← prod_const]
        apply prod_congr rfl
        intro i hi
        exact ite_eq_right (fun hd' => (mem_sdiff.mp hi).2 (hW hd'))
      rw [hout, weight]
      ring
    next hW =>
      obtain ⟨v,hvd,hvw⟩ := not_subset.mp hW
      rw [prod_eq_zero (mem_sdiff.mpr ⟨hd hvd,hvw⟩) (show g v = 0 from ite_eq_left hvd),
        mul_zero]
  · simp_rw [hf]
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr hd,
      inter_eq_right.mpr hu, prod_const, prod_const]

def mass (G : Finset V) (t : ℝ) (B : Finset (Finset V)) (D : Finset V) :=
  hits B (weight G t) D

lemma mass_eq (G : Finset V) (t : ℝ) (B : Finset (Finset V)) (D : Finset V) :
    mass G t B D = ∑ W ∈ B with D ⊆ W, weight G t W := by
  rw [mass, hits, sum_filter]

lemma tilted_upper (hB : B ⊆ G.powerset) (hd : D ⊆ G) (hu : U ⊆ G)
    (hdu : Disjoint D U) (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : z ≤ 1) :
    (∑ W ∈ B with D ⊆ W, weight G t W * (1-z)^(W ∩ U).card) ≤
      t^D.card * (1-t*z)^U.card := by
  rw [sum_filter, ← tilted hd hu hdu t z]
  apply sum_le_sum_of_subset_of_nonneg hB
  intro W _ _
  split
  · exact mul_nonneg (weight_nonneg ht ht' W) (pow_nonneg (sub_nonneg.mpr hz) _)
  · exact le_rfl

lemma mass_le (hB : B ⊆ G.powerset) (hd : D ⊆ G) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mass G t B D ≤ t^D.card := by
  rw [mass_eq]
  simpa using tilted_upper hB hd (empty_subset _) (by simp) ht ht' (show (0:ℝ) ≤ 1 by norm_num)

lemma joint_mass (G D U : Finset V) (t : ℝ) (B : Finset (Finset V)) :
    (∑ W ∈ B with D ⊆ W, weight G t W * ((W ∩ U).card : ℝ)) =
       ∑ v ∈ U, mass G t B (insert v D) := by
  have heq : ∀ W : Finset V, ((W ∩ U).card : ℝ) =
      ∑ v ∈ U, if v ∈ W then (1:ℝ) else 0 := by
    intro W
    rw [sum_boole, filter_mem_eq_inter, inter_comm]
  simp_rw [heq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_filter, mass, hits]
  apply sum_congr rfl
  intro W _
  by_cases hw : D ⊆ W <;> by_cases hv : v ∈ W <;> simp [insert_subset_iff, hw, hv]

lemma weighted_log {ι : Type} {F : Finset ι} {w f : ι → ℝ} {P Z : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 < f i)
    (hP : 0 < P) (hZ : 0 < Z) (hm : ∑ i ∈ F, w i = P)
    (hz : ∑ i ∈ F, w i * f i ≤ Z) :
    ∑ i ∈ F, w i * Real.log (f i) ≤ P * Real.log (Z/P) := by
  have hzp : 0 < Z/P := by positivity
  have hb : ∀ i ∈ F, w i * Real.log (f i) ≤
      (P/Z) * (w i * f i) - w i + w i * Real.log (Z/P) := by
    intro i _
    have h := Real.log_le_sub_one_of_pos (div_pos (hf i) hzp)
    rw [Real.log_div (hf i).ne' hzp.ne', div_div_eq_mul_div] at h
    rw [show f i * P / Z = (P/Z)*f i by ring] at h
    linarith [mul_le_mul_of_nonneg_left h (hw i)]
  have hs := sum_le_sum hb
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hm] at hs
  have hle := mul_le_mul_of_nonneg_left hz (show 0 ≤ P/Z by positivity)
  rw [div_mul_cancel₀ _ hZ.ne'] at hle
  linarith

lemma tilt_saving (hz : 0 < z) (hz' : z ≤ 1/2) :
    z^2 ≤ z + (1-2*z) * Real.log (1-z) := by
  have h1 : 0 < 1-z := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have haux : -z/(1-z) ≤ Real.log (1-z) := by
    rw [show -z/(1-z) = 1-(1-z)⁻¹ by field_simp; ring]
    linarith
  refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left haux (by linarith : 0 ≤ 1-2*z)))
  field_simp
  nlinarith [show 0 ≤ z^3 by positivity]

/-- A finite marginal estimate. This uses a direct product computation
instead of relative entropy subadditivity. -/
theorem few_unlikely (hB : B ⊆ G.powerset) (hd : D ⊆ G) (hu : U ⊆ G)
    (hdu : Disjoint D U) (ht : 0 < t) (ht' : t ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1/2) (hγ : 0 < γ)
    (hlarge : γ * t^D.card ≤ mass G t B D)
    (hbad : ∀ v ∈ U, mass G t B (insert v D) ≤ t*(1-2*z) * mass G t B D) :
    (U.card : ℝ) * t * z^2 ≤ -Real.log γ := by
  let P := mass G t B D
  let Z := t^D.card * (1-t*z)^U.card
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hlarge
  have h1z : 0 < 1-z := by linarith
  have h1tz : 0 < 1-t*z := by nlinarith
  have hZ : 0 < Z := by unfold Z; positivity
  have hwl := weighted_log (P := P) (Z := Z)
    (fun W => weight_nonneg ht.le ht' (G := G) W)
    (f := fun W => (1-z)^(W ∩ U).card) (fun _ => by positivity) hp hZ
    (mass_eq G t B D).symm (tilted_upper hB hd hu hdu ht.le ht' (by linarith))
  simp_rw [Real.log_pow, ← mul_assoc] at hwl
  rw [← sum_mul, joint_mass] at hwl
  have hsum := sum_le_sum hbad
  rw [sum_const, nsmul_eq_mul] at hsum
  have hl : (U.card : ℝ)*t*(1-2*z)*Real.log (1-z) ≤ Real.log (Z / P) := by
    have hm := mul_le_mul_of_nonpos_right hsum (Real.log_nonpos h1z.le (by linarith))
    apply le_of_mul_le_mul_left _ hp
    change (∑ v ∈ U, mass G t B (insert v D)) * Real.log (1-z) ≤ P * Real.log (Z / P) at hwl
    rw [show P * ((U.card : ℝ)*t*(1-2*z)*Real.log (1-z)) =
       U.card * (t*(1-2*z) * mass G t B D) * Real.log (1-z) by unfold P; ring]
    exact hm.trans hwl
  have hupp : Real.log (Z/P) ≤ -(U.card : ℝ)*t*z - Real.log γ := by
    have hgd := Real.log_le_log (by positivity) hlarge
    rw [Real.log_mul hγ.ne' (pow_pos ht _).ne'] at hgd
    have htlog := Real.log_le_sub_one_of_pos h1tz
    rw [Real.log_div hZ.ne' hp.ne']
    unfold Z P
    rw [Real.log_mul (pow_pos ht _).ne' (pow_pos h1tz _).ne', Real.log_pow (1-t*z)]
    linarith [mul_le_mul_of_nonneg_left htlog (Nat.cast_nonneg (α := ℝ) U.card)]
  have hfinal := hl.trans hupp
  linarith [mul_le_mul_of_nonneg_left (tilt_saving hz hz') (show 0 ≤ U.card * t by positivity)]

end
end BranchingCompletion

namespace BranchingCompletion
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {G : Finset V}

lemma insert_average (G : Finset V) (j : ℕ) (f : Finset V → ℝ) :
    (∑ C ∈ G.powersetCard j, ∑ v ∈ G \ C, f (insert v C)) =
      (j+1 : ℝ) * ∑ C ∈ G.powersetCard (j+1), f C := by
  trans ∑ C ∈ G.powersetCard (j+1), ∑ _v ∈ C, f C
  · rw [sum_sigma', sum_sigma']
    refine sum_bij'
      (fun p _ => ⟨insert p.2 p.1, p.2⟩)
      (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨C,v⟩ h
      obtain ⟨hc,hv⟩ := mem_sigma.mp h
      obtain ⟨hcg,hcj⟩ := mem_powersetCard.mp hc
      obtain ⟨hvg,hvc⟩ := mem_sdiff.mp hv
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hvg,hcg⟩,
        (card_insert_of_notMem hvc).trans (congrArg Nat.succ hcj)⟩, mem_insert_self _ _⟩
    · rintro ⟨C,v⟩ h
      obtain ⟨hc,hv⟩ := mem_sigma.mp h
      obtain ⟨hcg,hcj⟩ := mem_powersetCard.mp hc
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hcg,
        by simp only [card_erase_of_mem hv, hcj, Nat.add_sub_cancel]⟩,
        mem_sdiff.mpr ⟨hcg hv, notMem_erase _ _⟩⟩
    · rintro ⟨C,v⟩ h
      have hv : v ∉ C := (mem_sdiff.mp (mem_sigma.mp h).2).2
      simp [erase_insert hv]
    · rintro ⟨C,v⟩ h
      have hv : v ∈ C := (mem_sigma.mp h).2
      simp [insert_erase hv]
    · intro p _
      rfl
  · rw [mul_sum]
    apply sum_congr rfl
    intro C hc
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hc).2, Nat.cast_add, Nat.cast_one]

open scoped Classical

def cost (good : Finset V → Prop) (C : Finset V) : ℝ := if good C then 0 else 1

theorem bad_count {a : ℕ} {ε : ℝ} {good : Finset V → Prop} (hε : 0 ≤ ε)
    (hg : good ∅)
    (hb : ∀ C ⊆ G, C.card < a → good C →
      (∑ v ∈ G \ C, cost good (insert v C)) ≤ ((G \ C).card : ℝ) * ε)
    (j : ℕ) (hj : j ≤ a) :
    (∑ C ∈ G.powersetCard j, cost good C) ≤
      (G.card.choose j : ℝ) * (j * ε) := by
  induction j with
  | zero => simp [cost,hg]
  | succ j ih =>
    have ih' := ih (by omega)
    have hb' : ∀ C ∈ G.powersetCard j,
        (∑ v ∈ G \ C, cost good (insert v C)) ≤
         ((G.card-j : ℕ):ℝ) * (cost good C + ε) := by
      intro C hc
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hc
      by_cases h : good C
      · have hB := hb C hsub (by omega) h
        rw [card_sdiff_of_subset hsub, hcard] at hB
        simpa [cost, h] using hB
      · have hb1 : ∀ v ∈ G \ C, cost good (insert v C) ≤ 1 := by
          intro v _
          unfold cost
          split <;> norm_num
        refine (sum_le_sum hb1).trans ?_
        rw [sum_const, card_sdiff_of_subset hsub, hcard, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [cost, h] using hε
    have hsum := sum_le_sum hb'
    rw [insert_average G j (cost good), ← mul_sum, sum_add_distrib, sum_const,
      nsmul_eq_mul, card_powersetCard] at hsum
    have hid : (G.card.choose (j+1) : ℝ) * (j+1) =
        (G.card.choose j : ℝ) * ((G.card-j : ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq G.card j
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
    refine hsum.trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    have hstep := mul_le_mul_of_nonneg_left ih' (show 0 ≤ ((G.card-j : ℕ):ℝ) by positivity)
    linarith [congrArg (fun z => z*((j:ℝ)+1)*ε) hid]

end
end BranchingCompletion

namespace BranchingCompletion
open BranchingSpread Finset
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G D C : Finset V}
variable {B : Finset (Finset V)} {t z γ σ ε : ℝ} {a K : ℕ}

def Good (G : Finset V) (B : Finset (Finset V)) (t z : ℝ) (D C : Finset V) : Prop :=
   Disjoint D C ∧ mass G t B D * (t*(1-2*z))^C.card ≤ mass G t B (D ∪ C)

lemma good_density (h : Good G B t z D C)
    (ht : 0 < t) (hz : 0 < z) (hz' : z ≤ 1/2) (hγ : 0 < γ)
    (hle : C.card ≤ a) (ha : 2*a*z ≤ 1/2)
    (hd : γ * t^D.card ≤ mass G t B D) :
    γ/2 * t^(D ∪ C).card ≤ mass G t B (D ∪ C) := by
  have hC : (C.card : ℝ) ≤ a := by exact_mod_cast hle
  have hpow : (1/2:ℝ) ≤ (1-2*z)^C.card := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(2*z)) _)
    nlinarith
  rw [card_union_of_disjoint h.1, pow_add]
  have hbase := mul_le_mul_of_nonneg_right hd (show 0 ≤ t^C.card by positivity)
  have hm := mul_le_mul hbase hpow (by norm_num) (le_trans (by positivity) hbase)
  refine le_trans ?_ h.2
  rw [mul_pow]
  linarith

lemma good_extend (h : Good G B t z D C)
    (ht : 0 < t) (hz' : z ≤ 1/2) (v : V) (hv : v ∉ D ∪ C)
    (hstep : t*(1-2*z)*mass G t B (D ∪ C) ≤ mass G t B (insert v (D ∪ C))) :
    Good G B t z D (insert v C) := by
  obtain ⟨hvd,hvc⟩ := not_or.mp (mt mem_union.mpr hv)
  refine ⟨disjoint_insert_right.mpr ⟨hvd,h.1⟩,?_⟩
  rw [union_insert, card_insert_of_notMem hvc, pow_succ]
  refine le_trans ?_ hstep
  linarith [mul_le_mul_of_nonneg_left h.2
    (mul_nonneg ht.le (show 0 ≤ 1-2*z by linarith))]

lemma one_more (hB : B ⊆ G.powerset) (ht : 0 < t) (ht' : t ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1/2) (ha : 2*a*z ≤ 1/2)
    (hγ : 0 < γ) (hd : D ⊆ G) (hc : C ⊆ G)
    (hlarge : γ * t^D.card ≤ mass G t B D) (hle : C.card ≤ a) (h : Good G B t z D C) :
    (∑ v ∈ G \ C, cost (Good G B t z D) (insert v C)) ≤
       D.card + (-Real.log (γ/2)) / (t*z^2) := by
  let U := (G \ (D ∪ C)).filter (fun v => ¬ Good G B t z D (insert v C))
  have hsub : U ⊆ G \ (D ∪ C) := filter_subset _ _
  obtain ⟨hug,hdu⟩ := subset_sdiff.mp hsub
  have hbad : ∀ v ∈ U, mass G t B (insert v (D ∪ C)) ≤ t*(1-2*z) * mass G t B (D ∪ C) := by
    intro v hv
    obtain ⟨hv',hfail⟩ := mem_filter.mp hv
    exact le_of_not_ge (fun hvstep => hfail (good_extend h ht hz' v
      (mem_sdiff.mp hv').2 hvstep))
  have hcount := few_unlikely hB (union_subset hd hc) hug hdu.symm ht ht' hz hz'
    (by positivity) (good_density h ht hz hz' hγ hle ha hlarge) hbad
  have hU : (U.card : ℝ) ≤ (-Real.log (γ/2))/(t*z^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  let bad := fun v => ¬ Good G B t z D (insert v C)
  have hsum : (∑ v ∈ G \ C, cost (Good G B t z D) (insert v C)) =
      (((G \ C).filter bad).card : ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro v _
    simp [cost,ite_not]
  have hcover : (G \ C).filter bad ⊆ D ∪ U := by
    intro v hv
    obtain ⟨hvc,hfail⟩ := mem_filter.mp hv
    by_cases hvd : v ∈ D
    · exact mem_union_left _ hvd
    · obtain ⟨hvg,hnc⟩ := mem_sdiff.mp hvc
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvg,
        by simp [hvd,hnc]⟩,hfail⟩)
  have hcard := (card_le_card hcover).trans (card_union_le D U)
  rw [hsum]
  refine le_trans ?_ (add_le_add le_rfl hU)
  exact_mod_cast hcard

theorem typical (hB : B ⊆ G.powerset) (ht : 0 < t) (ht' : t ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1/2) (ha : 2*a*z ≤ 1/2)
    (hγ : 0 < γ) (hd : D ⊆ G) (hlarge : γ * t^D.card ≤ mass G t B D)
    (hε : 0 ≤ ε)
    (hbound : D.card + (-Real.log (γ/2))/(t*z^2) ≤ ((G.card-a : ℕ) : ℝ)*ε) :
    (∑ C ∈ G.powersetCard a, cost (Good G B t z D) C) ≤
      (G.card.choose a : ℝ) * (a * ε) := by
  apply bad_count (a := a) hε (by simp [Good]) _ a le_rfl
  intro C hc hle h
  refine (one_more hB ht ht' hz hz' ha hγ hd hc hlarge hle.le h).trans (hbound.trans ?_)
  rw [card_sdiff_of_subset hc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left hle.le G.card) hε

end
end BranchingCompletion

namespace BranchingCompletion
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G D C : Finset V}
variable {B : Finset (Finset V)} {t z γ σ ε : ℝ} {a K : ℕ}

/-- Conditional containment after reserving a maximizing set. -/
structure Reserved (G : Finset V) (B : Finset (Finset V)) (t γ σ : ℝ) (D : Finset V) : Prop where
  contained : D ⊆ G
  occurs : ∃ W ∈ B, D ⊆ W
  dense : γ*t^D.card ≤ mass G t B D
  decay : ∀ J ⊆ G, Disjoint D J → mass G t B (D ∪ J) ≤ σ^J.card * mass G t B D

lemma reserve (hB : B ⊆ G.powerset) (ht : 0 < t) (ht' : t ≤ 1)
    (htσ : t ≤ σ) (hγ : 0 < γ) (hcap : (t/σ)^(K+1) < γ)
    (hdense : γ ≤ mass G t B ∅) :
    ∃ D : Finset V, D.card ≤ K ∧ Reserved G B t γ σ D := by
  have hσ := ht.trans_le htσ
  let score := fun D => mass G t B D / σ^D.card
  obtain ⟨D,hD,hmax⟩ := exists_max_image G.powerset score (powerset_nonempty G)
  have hd := mem_powerset.mp hD
  have hl : γ ≤ mass G t B D / σ^D.card := by
    refine hdense.trans ?_
    simpa [score] using hmax ∅ (mem_powerset.mpr (empty_subset _))
  have hm := (le_div_iff₀ (by positivity)).mp hl
  have hp := lt_of_lt_of_le (show 0 < γ*σ^D.card by positivity) hm
  have he : ∃ W ∈ B, D ⊆ W := by
    by_contra! hnone
    have hzero : mass G t B D = 0 := by
      rw [mass, hits]
      exact sum_eq_zero (fun W hW => ite_eq_right (hnone W hW))
    linarith
  refine ⟨D,?_,⟨hd,he,?_,?_⟩⟩
  · by_contra! hlt
    have hratio : t/σ ≤ 1 := (div_le_one hσ).mpr htσ
    have hlower : γ ≤ (t/σ)^D.card := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact hm.trans (mass_le hB hd ht.le ht')
    exact hcap.not_ge (hlower.trans (pow_le_pow_of_le_one (by positivity) hratio hlt))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htσ _) hγ.le).trans hm
  · intro J hj hdis
    have hs := hmax (D ∪ J) (mem_powerset.mpr (union_subset hd hj))
    unfold score at hs
    rw [card_union_of_disjoint hdis, pow_add] at hs
    field_simp at hs
    linarith

end
end BranchingCompletion

namespace BranchingCompletion
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G D C J H : Finset V}
variable {B : Finset (Finset V)} {t z γ σ ε u : ℝ} {a K : ℕ}

lemma after_conditioning
    (ht : 0 < t) (hγ : 0 < γ) (hσ : 0 ≤ σ) (hu : σ ≤ u)
    (hres : Reserved G B t γ σ D) (hg : Good G B t z D C) (hc : C ⊆ G)
    (hbudget : σ^(C.card+1) ≤ u*(t*(1-2*z))^C.card)
    (hJ : J ⊆ G) (hdis : Disjoint (D ∪ C) J) :
    mass G t B ((D ∪ C) ∪ J) ≤ u^J.card * mass G t B (D ∪ C) := by
  by_cases hj : J.card = 0
  · simp [card_eq_zero.mp hj]
  have hj1 : 1 ≤ J.card := Nat.one_le_iff_ne_zero.mpr hj
  have hu0 := hσ.trans hu
  have hmd := (show 0 ≤ γ*t^D.card by positivity).trans hres.dense
  obtain ⟨hdj,hcj⟩ := disjoint_union_left.mp hdis
  have hcoef : σ^(C.card+J.card) ≤ u^J.card * (t*(1-2*z))^C.card := by
    have hh := mul_le_mul hbudget (pow_le_pow_left₀ hσ hu (J.card-1))
      (pow_nonneg hσ _) ((pow_nonneg hσ _).trans hbudget)
    rw [← pow_add, show C.card + 1 + (J.card-1) = C.card + J.card by omega] at hh
    refine hh.trans (le_of_eq ?_)
    conv => rhs; lhs; rw [show J.card = (J.card-1)+1 by omega, pow_succ]
    ring
  rw [union_assoc]
  have hdec := hres.decay (C ∪ J) (union_subset hc hJ)
    (disjoint_union_right.mpr ⟨hg.1,hdj⟩)
  rw [card_union_of_disjoint hcj] at hdec
  refine (hdec.trans (mul_le_mul_of_nonneg_right hcoef hmd)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hg.2 (pow_nonneg hu0 J.card)]

/-- Attach to each residual set its conditional mass, keeping the original
witness relation as a statement about actual members of the family. -/
theorem conditioned_law (hB : B ⊆ G.powerset) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : 0 < mass G t B H) (hu : 0 ≤ u)
    (hdec : ∀ J ⊆ G, Disjoint H J →
      mass G t B (H ∪ J) ≤ u^J.card * mass G t B H) :
    ∃ T : Finset (Finset V), ∃ w : Finset V → ℝ,
      (∀ E ∈ T, E ⊆ G) ∧ (∀ E ∈ T, 0 ≤ w E) ∧ (∑ E ∈ T, w E) = 1 ∧
      (∀ J, hits T w J ≤ u^J.card) ∧
      (∀ E ∈ T, ∃ W ∈ B, H ⊆ W ∧ W ⊆ H ∪ E) := by
  let F := B.filter (fun W => H ⊆ W)
  let P := mass G t B H
  let g : Finset V → Finset V := fun W => W \ H
  let w := fun W => weight G t W / P
  have hp0 : 0 < P := hp
  have hw : ∀ W, 0 ≤ w W := fun W => div_nonneg (weight_nonneg ht ht' W) hp.le
  have hfg : ∀ W ∈ F, W ⊆ G := fun W hW => mem_powerset.mp (hB (mem_filter.mp hW).1)
  refine ⟨F.image g, transport F w g,?_,?_,?_,?_,?_⟩
  · intro E hE
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hE
    exact sdiff_subset.trans (hfg W hW)
  · intro E _
    exact sum_nonneg (fun W _ => hw W)
  · have heq : (∑ E ∈ F.image g, transport F w g E) = ∑ W ∈ F, w W :=
      sum_image' w (fun W _ => rfl)
    rw [heq]
    unfold w F P
    rw [← sum_div, ← mass_eq, div_self hp.ne']
  · intro J
    rw [transport_hits]
    by_cases hj : ∃ W ∈ F, J ⊆ g W
    · obtain ⟨W,hW,hwj⟩ := hj
      obtain ⟨hjs,hdis⟩ := subset_sdiff.mp hwj
      have hbound := hdec J (hjs.trans (hfg W hW)) hdis.symm
      have heq : (∑ S ∈ F, if J ⊆ g S then w S else 0) = mass G t B (H ∪ J)/P := by
        unfold F w
        rw [sum_filter, mass, hits, sum_div]
        apply sum_congr rfl
        intro S _
        by_cases h : H ⊆ S <;> by_cases h' : J ⊆ S <;>
          simp [g, subset_sdiff, hdis, union_subset_iff, h, h']
      rw [heq, div_le_iff₀ hp0]
      exact hbound
    · push Not at hj
      rw [sum_eq_zero (fun W hW => ite_eq_right (hj W hW))]
      exact pow_nonneg hu _
  · intro E hE
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hE
    obtain ⟨hb,hh⟩ := mem_filter.mp hW
    exact ⟨W,hb,hh,by simp [g,union_sdiff_self_eq_union,subset_union_right]⟩

end
end BranchingCompletion

namespace BranchingCompletion
open Finset BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G N D C : Finset V}
variable {B : Finset (Finset V)} {t z γ σ ε κ A : ℝ} {a K T X : ℕ}

def fails (B : Finset (Finset V)) (D C W : Finset V) : ℝ :=
  if ∃ S ∈ B, C ⊆ S ∧ S ⊆ C ∪ D ∪ W then 0 else 1

lemma witness (hB : B ⊆ G.powerset) (hG : G ⊆ N) (ht : 0 < t) (ht' : t ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1/2) (ha : 2*a*z ≤ 1/2) (hγ : 0 < γ)
    (htσ : t ≤ σ) (hσκ : σ ≤ 1/κ) (hbudget : σ^(a+1) ≤ 1/κ*(t*(1-2*z))^a)
    (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hle : κ ≤ A^T) (hT : 0 < T)
    (hp : 128*A/κ ≤ 1) (hrate : budget T X N.card * (128*A/κ) ≤ 1/2)
    (hd : Reserved G B t γ σ D) (hc : C ∈ G.powersetCard a) (hg : Good G B t z D C) :
    ber N (1/2) (fails B D C) ≤ N.card * (1/16:ℝ)^X := by
  obtain ⟨hcg,hca⟩ := mem_powersetCard.mp hc
  have hm := good_density hg ht hz hz' hγ hca.le ha hd.dense
  have hσ := ht.le.trans htσ
  have hdec := fun J => after_conditioning (J := J) ht hγ hσ hσκ hd hg hcg (by rwa [hca])
  obtain ⟨R,w,hground,hw,hmass,hspread,hcover⟩ :=
    conditioned_law hB ht.le ht' (lt_of_lt_of_le (by positivity) hm) (hσ.trans hσκ) hdec
  have hprob := finite_sampling hw hmass
    (fun E hE => ⟨(hground E hE).trans hG, card_le_card ((hground E hE).trans hG)⟩)
    hspread hA hκ hle hT hp hrate
  refine le_trans (ber_mono (by norm_num) (by norm_num) ?_) hprob
  intro W _
  unfold fails miss
  split
  · split <;> norm_num
  next hnone =>
    rw [ite_eq_right]
    rintro ⟨E,hE,hEW⟩
    obtain ⟨S,hS,hlo,hhi⟩ := hcover E hE
    apply hnone
    refine ⟨S,hS,subset_union_right.trans hlo,?_⟩
    rw [union_comm C D]
    exact hhi.trans (union_subset_union (Subset.refl _) hEW)

/-- Finite form of the completion lemma. The set D is available before C.
It occurs in an actual support member, including when the supplied support
has already been restricted to avoid one specified label. -/
theorem completion (hB : B ⊆ G.powerset) (hG : G ⊆ N) (ht : 0 < t) (ht' : t ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1/2) (ha : 2*a*z ≤ 1/2) (hγ : 0 < γ)
    (htσ : t ≤ σ) (hcap : (t/σ)^(K+1) < γ)
    (hε : 0 ≤ ε)
    (hcount : K + (-Real.log (γ/2))/(t*z^2) ≤ ((G.card-a : ℕ):ℝ)*ε)
    (hσκ : σ ≤ 1/κ) (hbudget : σ^(a+1) ≤ 1/κ*(t*(1-2*z))^a)
    (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hle : κ ≤ A^T) (hT : 0 < T)
    (hp : 128*A/κ ≤ 1) (hrate : budget T X N.card * (128*A/κ) ≤ 1/2)
    (hdense : γ ≤ mass G t B ∅) :
    ∃ D : Finset V, D ⊆ G ∧ D.card ≤ K ∧ (∃ S ∈ B, D ⊆ S) ∧
      (∑ C ∈ G.powersetCard a, cost (Good G B t z D) C) ≤
        (G.card.choose a : ℝ)*(a*ε) ∧
      (∀ C ∈ G.powersetCard a, Good G B t z D C →
        Disjoint D C ∧ ber N (1/2) (fails B D C) ≤ N.card * (1/16:ℝ)^X) := by
  obtain ⟨D,hcard,hd⟩ := reserve hB ht ht' htσ hγ hcap hdense
  refine ⟨D,hd.contained,hcard,hd.occurs,?_,?_⟩
  · exact typical hB ht ht' hz hz' ha hγ hd.contained hd.dense hε
      ((add_le_add (by exact_mod_cast hcard) le_rfl).trans hcount)
  · intro C hc hg
    exact ⟨hg.1, witness hB hG ht ht' hz hz' ha hγ htσ hσκ hbudget
      hA hκ hle hT hp hrate hd hc hg⟩

end
end BranchingCompletion

end Lemmata.SpanningTreeXcLowerBound
