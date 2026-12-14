module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Tree

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Fair conditional means, the fixed-size layer and normalization. The scaled
profile keeps the same left and right factors on every comparison row.
-/

namespace BranchingMean
open Finset BranchingSpread BranchingLists BranchingLayer BranchingReuse
  BranchingDraw BranchingCore BranchingPrune BranchingTree
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G I Y F : Finset V} {k r s : ℕ}

lemma ber_congr {f g : Finset V → ℝ} (h : ∀ W ⊆ G, f W = g W) (p : ℝ) :
    ber G p f = ber G p g :=
  sum_congr rfl fun _ hW => congrArg (_ * ·) (h _ (mem_powerset.mp hW))

lemma union_inter (hy : Y ⊆ I) {W : Finset V} (hw : W ⊆ G \ I) :
    (Y ∪ W) ∩ I = Y := by
  ext v
  simp only [mem_inter,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun h' => (mem_sdiff.mp (hw h')).2 h.2),
    fun h => ⟨Or.inl h,hy h⟩⟩

theorem condition (hi : I ⊆ G) (hy : Y ⊆ I) (f : Finset V → ℝ) :
    BranchingLists.cond G I Y f = ber (G \ I) (1/2) (fun W => f (Y ∪ W)) := by
  rw [BranchingLists.cond,mean,half_total,half_total,← mul_assoc]
  have hc : (2:ℝ)^I.card * (1/2)^G.card = (1/2)^(G \ I).card := by
    conv => lhs; arg 2; arg 2; rw [← card_sdiff_add_card_eq_card hi]
    rw [pow_add]
    field_simp
    rw [← mul_pow]
    norm_num
  rw [hc]
  congr 1
  simp only [masked,inter_eq_left.mpr hy,← sum_filter]
  refine sum_bij' (fun Q _ => Q \ I) (fun W _ => Y ∪ W) ?_ ?_ ?_ ?_ ?_
  · intro Q hQ
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hQ).1)
      (Subset.refl _))
  · intro W hW
    have hw := mem_powerset.mp hW
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hy.trans hi)
      (hw.trans sdiff_subset)),union_inter hy hw⟩
  · intro Q hQ
    have he := (mem_filter.mp hQ).2
    rw [← he]
    ext v
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  · intro W hW
    have hw := mem_powerset.mp hW
    ext v
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun h' => h.2 (hy h')),
      fun h => ⟨Or.inr h,(mem_sdiff.mp (hw h)).2⟩⟩
  · intro Q hQ
    have he : Y ∪ (Q \ I) = Q := by
      rw [← (mem_filter.mp hQ).2]
      ext v
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    rw [he]

lemma condition_le (hi : I ⊆ G) {f : Finset V → ℝ} (hn : ∀ Q, 0 ≤ f Q) :
    ber (G \ I) (1/2) (fun W => f (I ∪ W)) ≤
      2^I.card * ber G (1/2) f := by
  rw [← condition hi (Subset.refl _),BranchingLists.cond,mean]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ber_mono (by norm_num) (by norm_num)
  intro Q _
  unfold masked
  split
  · exact le_rfl
  · exact hn _

lemma on_layer (m : ℕ) (hm : m ≤ G.card) (f : Finset V → ℝ) (a : ℝ)
    (h : ∀ W ⊆ G, f W = if W.card = m then a else 0) :
    ber G (1/2) f = a * bin G.card (1/2) m := by
  rw [decompose,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [mul_comm a]
    congr 1
    rw [← layer_const (G := G) hm a]
    refine le_antisymm (layer_mono ?_) (layer_mono ?_) <;>
      intro S hs <;> obtain ⟨hS,he⟩ := mem_powersetCard.mp hs <;> simp [h S hS,he]
  · intro j hj hjm
    have hj' := mem_range.mp hj
    have hz : layer G j f = 0 := by
      conv => rhs; rw [← layer_const (G := G) (s := j) (by omega) 0]
      refine le_antisymm (layer_mono ?_) (layer_mono ?_) <;>
        intro S hs <;> obtain ⟨hS,he⟩ := mem_powersetCard.mp hs <;> simp [h S hS,he,hjm]
    rw [hz,mul_zero]

variable {H A Q : Finset V} {u : Fin r → Finset V → ℝ} {v : Fin r → Tree V k → ℝ}

def supports (H : Finset V) (s : ℕ) (u : Fin r → Finset V → ℝ) : Bank V r :=
  fun j => (H.powersetCard s).filter (fun S => 0 < u j S)

omit [DecidableEq V] in
lemma support_size (H : Finset V) (s : ℕ) (u : Fin r → Finset V → ℝ) :
    ∀ j, ∀ S ∈ supports H s u j, S.card = s :=
  fun _ _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2

structure Factorization [Fintype V] (H : Finset V) (s : ℕ)
    (u : Fin r → Finset V → ℝ) (v : Fin r → Tree V k → ℝ) : Prop where
  left : ∀ j S, 0 ≤ u j S
  right : ∀ j T, 0 ≤ v j T
  off : ∀ j S, S.card ≠ s → u j S = 0
  eqn : ∀ T, ∀ S ⊆ H, (∑ j, v j T * u j S) = if S.card = s then entry T S else 0

def peak (f : Finset V → ℝ) (F A : Finset V) :=
  (F \ A).powerset.sup' (powerset_nonempty _) (fun Q => f (A ∪ Q))

def normalized (f : Finset V → ℝ) (F A Q : Finset V) :=
  if Q ⊆ F \ A then f (A ∪ Q) / peak f F A else 0

variable {f : Finset V → ℝ}

lemma peak_place (f : Finset V → ℝ) (F A : Finset V) :
    ∃ Q ⊆ F \ A, peak f F A = f (A ∪ Q) := by
  obtain ⟨Q,hQ,h⟩ := exists_mem_eq_sup' (powerset_nonempty (F \ A)) (fun Q => f (A ∪ Q))
  exact ⟨Q,mem_powerset.mp hQ,h⟩

lemma peak_ge (f : Finset V → ℝ) (hq : Q ⊆ F \ A) : f (A ∪ Q) ≤ peak f F A :=
  le_sup' (fun R => f (A ∪ R)) (mem_powerset.mpr hq)

lemma peak_nn (hf : ∀ Q, 0 ≤ f Q) (F A : Finset V) : 0 ≤ peak f F A :=
  (hf _).trans (peak_ge f (empty_subset _))

lemma norm_nn (hf : ∀ Q, 0 ≤ f Q) (F A : Finset V) (Q : Finset V) :
    0 ≤ normalized f F A Q := by
  unfold normalized
  split
  · exact div_nonneg (hf _) (peak_nn hf _ _)
  · exact le_rfl

lemma norm_le (hf : ∀ Q, 0 ≤ f Q) (F A : Finset V) (Q : Finset V) :
    normalized f F A Q ≤ 1 := by
  unfold normalized
  split
  · rename_i hq
    rcases (peak_nn hf F A).eq_or_lt with hz | hp
    · simp [← hz]
    · exact (div_le_one hp).mpr (peak_ge f hq)
  · norm_num

lemma peak_norm (hf : ∀ Q, 0 ≤ f Q) (hq : Q ⊆ F \ A) :
    peak f F A * normalized f F A Q = f (A ∪ Q) := by
  rw [normalized,ite_eq_left hq]
  rcases (peak_nn hf F A).eq_or_lt with hz | hp
  · rw [← hz,zero_mul]
    exact le_antisymm (hf _) ((peak_ge f hq).trans hz.ge)
  · field_simp

variable [Fintype V] {w : Draw (Role k) F} {o : V → Fin k}

omit [DecidableEq V] in
lemma one_product (p : Factorization H s u v) (T : Tree V k) {S : Finset V} (hs : S ⊆ H)
    (j : Fin r) : v j T * u j S ≤ if S.card = s then entry T S else 0 := by
  rw [← p.eqn T S hs]
  exact single_le_sum (fun j _ => mul_nonneg (p.right j T) (p.left j _)) (mem_univ j)

def amp (u : Fin r → Finset V → ℝ) (v : Fin r → Tree V k → ℝ) (w : Draw (Role k) F)
    (T : Tree V k) (j : Fin r) := v j T * peak (u j) F (points w)

def g (u : Fin r → Finset V → ℝ) (w : Draw (Role k) F) (j : Fin r)
    (J : Finset (Position k)) :=
  BranchingLists.cond (F \ points w) (inside w) (assignment w J)
    (normalized (u j) F (points w))

def term (u : Fin r → Finset V → ℝ) (v : Fin r → Tree V k → ℝ)
    (w : Draw (Role k) F) (T : Tree V k) (j : Fin r) (J : Finset (Position k)) :=
  amp u v w T j * g u w j J

lemma amp_nn (p : Factorization H s u v) (w : Draw (Role k) F) (T : Tree V k) (j : Fin r) :
    0 ≤ amp u v w T j := mul_nonneg (p.right _ _) (peak_nn (p.left _) _ _)

lemma term_nn (p : Factorization H s u v) (w : Draw (Role k) F) (T : Tree V k)
    (j : Fin r) (J : Finset (Position k)) : 0 ≤ term u v w T j J :=
  mul_nonneg (amp_nn p w T j) (mul_nonneg (by positivity)
    (mean_nn _ (masked_nn _ _ (norm_nn (p.left _) _ _))))

lemma amp_le (p : Factorization H s u v) (hf : F ⊆ H) (h : Function.Injective (value w))
    (o : V → Fin k) (j : Fin r) :
    amp u v w (column w h o) j ≤ 3*(k:ℝ) := by
  obtain ⟨Q,hq,he⟩ := peak_place (u j) F (points w)
  rw [amp,he]
  refine (one_product p _ ((union_subset (point_sub w) (hq.trans sdiff_subset)).trans hf) j).trans ?_
  split
  · exact comparison_le h o hq
  · positivity

omit [Fintype V] in
lemma fixed_sub (h : Function.Injective (value w)) (J : Finset (Position k))
    {Z : Finset V} (hz : Z ⊆ (F \ points w) \ inside w) :
    assignment w J ∪ Z ⊆ F \ points w :=
  union_subset ((assignment_sub w J).trans (inside_sub h)) (hz.trans sdiff_subset)

lemma term_average (p : Factorization H s u v) (h : Function.Injective (value w))
    (T : Tree V k) (j : Fin r) (J : Finset (Position k)) :
    term u v w T j J = ber ((F \ points w) \ inside w) (1/2)
      (fun Z => v j T * u j (points w ∪ (assignment w J ∪ Z))) := by
  rw [term,g,condition (inside_sub h) (assignment_sub w J),← ber_scale]
  apply ber_congr
  intro Z hz
  rw [amp,mul_assoc,peak_norm (p.left j) (fixed_sub h J hz)]

omit [Fintype V] in
lemma fixed_card (h : Function.Injective (value w)) (J : Finset (Position k))
    {Z : Finset V} (hz : Z ⊆ (F \ points w) \ inside w) :
    (points w ∪ (assignment w J ∪ Z)).card + J.card = 3*k+1+Z.card := by
  have h₁ := disjoint_sdiff.mono_right (fixed_sub h J hz)
  have h₂ : Disjoint (assignment w J) Z :=
    (disjoint_sdiff.mono_left (assignment_sub w J)).mono_right hz
  have hsum := card_sdiff_add_card_eq_card (coord_sub w J)
  rw [card_coords h,card_inside h] at hsum
  rw [card_union_of_disjoint h₁,card_union_of_disjoint h₂,card_points h,assignment]
  omega

omit [Fintype V] in
lemma free_card (h : Function.Injective (value w)) :
    ((F \ points w) \ inside w).card = F.card - (3*k+1) := by
  rw [card_sdiff_of_subset (inside_sub h),card_sdiff_of_subset (point_sub w),
    card_points h,card_inside h]
  omega

def layerMass (s k m : ℕ) := bin (2*s-(3*k+1)) (1/2) (s-(3*k+1)+m)

/-- The main mass identity. No rescaling or averaging of the right factors
between the different choices of J occurs. -/
theorem mass (p : Factorization H s u v) (hf : F ⊆ H) (h : Function.Injective (value w))
    (o : V → Fin k) (hs : 3*k+1 ≤ s) (hb : F.card = 2*s)
    (J : Finset (Position k)) :
    (∑ j, term u v w (column w h o) j J) = coreCost J * layerMass s k J.card := by
  have hj' : J.card ≤ 2*k+1 := by
    rw [← card_inside h,← card_coords h J]
    exact card_le_card (coord_sub w J)
  have hnum : s-(3*k+1)+J.card ≤ ((F \ points w) \ inside w).card := by
    rw [free_card h,hb]
    omega
  simp_rw [term_average p h]
  rw [← ber_sum,layerMass,← hb,← free_card h]
  apply on_layer _ hnum
  intro Z hz
  have hq := fixed_sub h J hz
  have hsh := (union_subset (point_sub w) (hq.trans sdiff_subset)).trans hf
  have he := fixed_card h J hz
  have hiff : (points w ∪ (assignment w J ∪ Z)).card = s ↔ Z.card = s-(3*k+1)+J.card :=
    by omega
  rw [p.eqn _ _ hsh,comparison_slack h o hq (union_inter (assignment_sub w J) hz)]
  simp only [hiff]

theorem full_zero (p : Factorization H s u v) (hf : F ⊆ H)
    (h : Function.Injective (value w)) (o : V → Fin k) (hs : 3*k+1 ≤ s)
    (hb : F.card = 2*s) (j : Fin r) :
    term u v w (column w h o) j ∅ = 0 := by
  have hm := mass p hf h o hs hb ∅
  rw [cost_empty,zero_mul] at hm
  refine le_antisymm ?_ (term_nn p _ _ _ _)
  exact (single_le_sum (fun j' _ => term_nn p w (column w h o) j' ∅) (mem_univ j)).trans hm.le

variable {W : Bank V r} {U : Finset V → Bank V r} {N : Finset V} {ν τ : ℝ}

omit [Fintype V] in
lemma event_nn (B : Finset (Finset V)) (S : Finset V) : 0 ≤ event B S := by
  unfold event
  split <;> norm_num

lemma norm_support (p : Factorization H s u v) (hf : F ⊆ H) (ha : A ⊆ F)
    (j : Fin r) (hq : Q ⊆ F \ A) {z : V} (hz : z ∉ A ∪ Q) :
    normalized (u j) F A Q ≤ event (omitLabel (supports H s u j) z) (A ∪ Q) := by
  rcases (p.left j (A ∪ Q)).eq_or_lt with he | hp
  · rw [normalized,ite_eq_left hq,← he,zero_div]
    exact event_nn _ _
  · have hcard : (A ∪ Q).card = s := by
      by_contra hn
      exact hp.ne' (p.off j _ hn)
    have hg := (union_subset ha (hq.trans sdiff_subset)).trans hf
    have hm : A ∪ Q ∈ omitLabel (supports H s u j) z :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hg,hcard⟩,hp⟩,hz⟩
    rw [event,ite_eq_left hm]
    exact norm_le (p.left j) _ _ _

lemma omitted_bound (p : Factorization H s u v) (hf : F ⊆ H)
    (h : Function.Injective (value w)) (j : Fin r) (i : Fin k) :
    g u w j {.x i} ≤ 2^(3*k+1) *
      ber F (1/2) (event (omitLabel (supports H s u j) (coord w (.x i)))) := by
  let E := event (omitLabel (supports H s u j) (coord w (.x i)))
  have he : (2:ℝ)^(3*k+1) = 2^(inside w).card * 2^(points w).card := by
    rw [card_inside h,card_points h,← pow_add,show 3*k+1 = 2*k+1+k by omega]
  rw [g,BranchingLists.cond,mean,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (condition_le (point_sub w) (f := E) (event_nn _))
  apply ber_mono (by norm_num) (by norm_num)
  intro Q hQ
  unfold masked
  split
  · rename_i heq
    apply norm_support p hf (point_sub w) j hQ
    intro hz
    have hmem := (mem_union.mp hz).resolve_left (in_points h _)
    have ht : coord w (.x i) ∈ Q ∩ inside w := mem_inter.mpr ⟨hmem,in_inside _ _⟩
    rw [heq] at ht
    exact (assignment_bit h _ _).mp (mem_inter.mp ht).1 (mem_singleton_self _)
  · exact event_nn _ _

omit [DecidableEq V] in
lemma zero_right (p : Factorization H s u v) {T : Tree V k} {j : Fin r}
    {S : Finset V} (hs : S ∈ supports H s u j) (he : entry T S = 0) :
    v j T = 0 := by
  obtain ⟨hS,hpos⟩ := mem_filter.mp hs
  have h := one_product p T (mem_powersetCard.mp hS).1 j
  rw [he,ite_self] at h
  exact le_antisymm (nonpos_of_mul_nonpos_left h hpos) (p.right j T)

/-- Either the critical label forces a small conditional mean, or a stored
set supplies an actual connected row, making the common right factor zero. -/
theorem boundary (p : Factorization H s u v) (hf : F ⊆ H)
    (sound : Sound N (supports H s u) W U w o)
    (hcrit : ∀ j, ∀ z ∈ F, critical (W j) z →
      ber F (1/2) (event (omitLabel (supports H s u j) z)) ≤ ν)
    (hτ : 0 ≤ τ) (hsmall : (2:ℝ)^(3*k+1)*ν ≤ τ)
    (i : Fin k) (j : Fin r) (hsp : special U i j w) :
    term u v w (column w sound.inj o) j {.x i} ≤ 3*(k:ℝ)*τ := by
  by_cases hc : critical (W j) (coord w (.x i))
  · have hg := (omitted_bound p hf sound.inj j i).trans
      ((mul_le_mul_of_nonneg_left (hcrit j _ (w _).property hc) (by positivity)).trans hsmall)
    exact (mul_le_mul_of_nonneg_left hg (amp_nn p w _ j)).trans
      (mul_le_mul_of_nonneg_right (amp_le p hf sound.inj o j) hτ)
  · obtain ⟨S,hS,he⟩ := stored_zero sound i j hsp hc
    rw [term,amp,zero_right p hS he,zero_mul,zero_mul]
    positivity

end
end BranchingMean

end Lemmata.SpanningTreeXcLowerBound
