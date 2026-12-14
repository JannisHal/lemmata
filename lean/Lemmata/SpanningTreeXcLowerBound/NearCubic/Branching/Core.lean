module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Draw
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Lists
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Reuse
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Choose a labeled core with a single endpoint assignment. The numerical
lists may depend arbitrarily on all endpoints, while the stored sets must
be fixed before the core is drawn.
-/
namespace BranchingCore
open Finset BranchingDraw BranchingReuse BranchingLists BranchingLayer
  BranchingPrune BranchingCompletion
open scoped Classical
noncomputable section

variable {V R : Type} [DecidableEq V] [Fintype R] [DecidableEq R]
variable {F : Finset V} {m : ℕ} {θ P : ℝ}

lemma cost_bound (F : Finset V) [Nonempty ↥F] (S : Finset R) (U : Finset (Finset V))
    (hθ : 0 < θ) (hs : (S.card:ℝ) ≤ F.card*θ) (hu : bill U θ ≤ P)
    (hcard : ∀ J ∈ U, m ≤ J.card) :
    avg (fun x : Draw R F => test (∃ J ∈ U, J ⊆ block S x)) ≤
      P * ((S.card:ℝ)/(F.card*θ))^m := by
  let y := (S.card:ℝ)/(F.card*θ)
  have hf : (0:ℝ) < F.card := by
    exact_mod_cast (show 0 < F.card by rw [← Fintype.card_coe]; exact Fintype.card_pos)
  have hy0 : 0 ≤ y := by unfold y; positivity
  have hy1 : y ≤ 1 := (div_le_one (by positivity)).mpr hs
  have he : (S.card:ℝ)/F.card = θ*y := by unfold y; field_simp
  refine (avg_union (S := U) (U := fun J x => test (J ⊆ block S x))
    (fun _ _ _ => test_nn _) (fun x ⟨J,hJ,h⟩ => ⟨J,hJ,(yes h).ge⟩)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (pow_nonneg hy0 m))
  rw [bill,sum_mul]
  apply sum_le_sum
  intro J hJ
  refine (label_bound F S J).trans ?_
  calc
    _ ≤ ((S.card:ℝ)/F.card)^J.card := by
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.descFactorial_le_pow S.card J.card
    _ = θ^J.card * y^J.card := by rw [he,mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0 hy1 (hcard J hJ))
      (by positivity)

open Position

def positionEquiv (k : ℕ) : Position k ≃ Option (Fin k ⊕ Fin k) where
  toFun
    | center => none
    | x i => some (.inl i)
    | y i => some (.inr i)
  invFun
    | none => center
    | some (.inl i) => x i
    | some (.inr i) => y i
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance (k : ℕ) : Fintype (Position k) := Fintype.ofEquiv _ (positionEquiv k).symm

abbrev Role (k : ℕ) := Position k ⊕ Fin k
abbrev mid {k : ℕ} : Position k → Role k := Sum.inl
abbrev ep {k : ℕ} : Fin k → Role k := Sum.inr
def ends (k : ℕ) := univ.image (@ep k)
def inner (k : ℕ) := univ.image (@mid k)
def pair {k : ℕ} (i : Fin k) : Finset (Role k) := {mid (x i),mid (y i)}
def rest {k : ℕ} (i : Fin k) : Finset (Role k) :=
  univ \ {ep i,mid (x i),mid (y i)}

variable {k : ℕ}

@[simp] lemma card_position (k : ℕ) : Fintype.card (Position k) = 2*k+1 := by
  rw [Fintype.card_congr (positionEquiv k)]
  simp [two_mul]

@[simp] lemma card_role (k : ℕ) : Fintype.card (Role k) = 3*k+1 := by
  simp [Role]
  omega

@[simp] lemma card_ends (k : ℕ) : (ends k).card = k := by
  simp [ends,ep,card_image_of_injective _ Sum.inr_injective]

@[simp] lemma card_inner (k : ℕ) : (inner k).card = 2*k+1 := by
  simp [inner,mid,card_image_of_injective _ Sum.inl_injective]

@[simp] lemma card_pair (i : Fin k) : (pair i).card = 2 := by simp [pair,mid]

@[simp] lemma card_rest (i : Fin k) : (rest i).card = 3*k-2 := by
  rw [rest,card_sdiff_of_subset (subset_univ _),card_univ,card_role]
  simp [ep,mid]

@[simp] lemma end_in (k : ℕ) : Disjoint (ends k) (inner k) := by
  simp [disjoint_left,ends,inner,ep,mid]

@[simp] lemma end_pair (i : Fin k) : Disjoint (ends k) (pair i) := by
  simp [disjoint_left,ends,pair,ep,mid]

@[simp] lemma other_pair (i : Fin k) : Disjoint (rest i) (pair i) := by
  simp [disjoint_right,rest,pair,ep,mid]

lemma separate {i j : Fin k} (h : i ≠ j) : Disjoint (pair i) (pair j) := by
  simp [disjoint_left,pair,mid,h]

variable {r Δ : ℕ} {U : Finset V → Bank V r} {Q : ℝ}

def large (U : Finset V → Bank V r) (j : Fin r) (w : Draw (Role k) F) :=
  ∃ J ∈ (U (block (ends k) w) j).filter (fun J => 3 ≤ J.card), J ⊆ block (inner k) w

def special (U : Finset V → Bank V r) (i : Fin k) (j : Fin r) (w : Draw (Role k) F) :=
  ∃ J ∈ (U (block (ends k) w) j).filter (fun J => J.card = 2), J ⊆ block (pair i) w

def chance (P θ : ℝ) (b : ℕ) := P * (2/((b:ℝ)*θ))^2

structure ListBounds (U : Finset V → Bank V r) (k b : ℕ) (θ P Q : ℝ) : Prop where
  θpos : 0 < θ
  pnn : 0 ≤ P
  size : ((2*k+1:ℕ):ℝ) ≤ b*θ
  pairSize : 2 ≤ b*θ
  pairBill : ∀ A j, bill ((U A j).filter (fun J => J.card = 2)) θ ≤ P
  allBill : ∀ A j, bill (U A j) θ ≤ Q

lemma chance_nn (hp : 0 ≤ P) (θ : ℝ) (b : ℕ) : 0 ≤ chance P θ b :=
  mul_nonneg hp (sq_nonneg _)

variable [Nonempty ↥F]

lemma large_prob (hb : ListBounds U k F.card θ P Q) (j : Fin r) :
    avg (fun w : Draw (Role k) F => test (large U j w)) ≤
      Q * (((2*k+1:ℕ):ℝ)/(F.card*θ))^3 := by
  rw [avg_resample (inner k)]
  conv => rhs; rw [← avg_const (Ω := Draw (Role k) F) (Q * _)]
  apply avg_mono
  intro w
  let L := U (block (ends k) w) j
  let A := L.filter (fun J => 3 ≤ J.card)
  have ht := cost_bound F (inner k) A (m := 3) hb.θpos (by rw [card_inner]; exact hb.size)
    ((bill_mono hb.θpos.le (filter_subset _ _)).trans (hb.allBill _ _))
    (fun _ h => (mem_filter.mp h).2)
  rw [card_inner] at ht
  simp only [large,block_out (end_in k),block_in (Subset.refl _)]
  exact ht

lemma special_prob (hb : ListBounds U k F.card θ P Q) (i : Fin k) (j : Fin r)
    (w : Draw (Role k) F) :
    avg (fun y => test (special U i j (splice (pair i) w y))) ≤ chance P θ F.card := by
  have ht := cost_bound F (pair i) _ (m := 2) hb.θpos
    (by rw [card_pair,Nat.cast_ofNat]; exact hb.pairSize)
    (hb.pairBill (block (ends k) w) j) (fun _ h => (mem_filter.mp h).2.ge)
  rw [card_pair,Nat.cast_ofNat] at ht
  simp only [special,block_out (end_pair i),block_in (Subset.refl _)]
  exact ht

def blocked (U : Finset V → Bank V r) (J : Finset (Fin r)) (i : Fin k)
    (w : Draw (Role k) F) := ∃ j ∈ J, special U i j w

lemma blocked_prob (hb : ListBounds U k F.card θ P Q) (J : Finset (Fin r)) (hj : J.card ≤ Δ)
    (i : Fin k) (w : Draw (Role k) F) :
    avg (fun y => test (blocked U J i (splice (pair i) w y))) ≤
      Δ * chance P θ F.card := by
  refine (avg_union (S := J) (U := fun j y => test (special U i j (splice (pair i) w y)))
    (fun _ _ _ => test_nn _) (fun _ ⟨j,hj',h⟩ => ⟨j,hj',(yes h).ge⟩)).trans ?_
  refine (sum_le_sum (fun j _ => special_prob hb i j w)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (chance_nn hb.pnn _ _)

omit [Nonempty ↥F] in
lemma blocked_out (J : Finset (Fin r)) {i i' : Fin k} (h : i' ≠ i) (w y : Draw (Role k) F) :
    blocked U J i' (splice (pair i) w y) = blocked U J i' w := by
  simp only [blocked,special,block_out (end_pair i),block_out (separate h)]

lemma blocked_many (hb : ListBounds U k F.card θ P Q) (J : Finset (Fin r)) (hj : J.card ≤ Δ)
    (E : Finset (Fin k)) :
    avg (fun w : Draw (Role k) F => test (∀ i ∈ E, blocked U J i w)) ≤
      (Δ * chance P θ F.card)^E.card := by
  induction E using Finset.induction_on with
  | empty =>
    have he : ∀ w : Draw (Role k) F, test (∀ i ∈ (∅ : Finset (Fin k)), blocked U J i w) = 1 :=
      fun w => yes (by simp)
    simp only [he,avg_const,card_empty,pow_zero]
    exact le_rfl
  | @insert i E hi ih =>
    let first := fun w : Draw (Role k) F => test (∀ l ∈ E, blocked U J l w)
    let last := fun w : Draw (Role k) F => test (blocked U J i w)
    have hkeep : ∀ w y, first (splice (pair i) w y) = first w := by
      intro w y
      unfold first
      congr 1
      exact propext (forall_congr' fun l =>
        forall_congr' fun hl => Iff.of_eq (blocked_out J (by rintro rfl; contradiction) w y))
    have he : ∀ w : Draw (Role k) F, test (∀ l ∈ insert i E, blocked U J l w) =
        first w * last w := by
      intro w
      by_cases hi' : blocked U J i w <;> simp [first,last,test,hi']
    simp_rw [he,card_insert_of_notMem hi,pow_succ]
    refine (average_product (pair i) first last _ (fun _ => test_nn _) hkeep
      (blocked_prob hb J hj i)).trans ?_
    exact mul_le_mul_of_nonneg_right ih
      (mul_nonneg (by positivity) (chance_nn hb.pnn _ _))

variable {N : Finset V} {B W : Bank V r} {m₀ : ℕ} {Λ : ℝ}

def stranded (W : Bank V r) (U : Finset V → Bank V r) (w : Draw (Role k) F) :=
  ∃ z ∈ F, ∀ i ∈ (univ : Finset (Fin k)), blocked U (users W z) i w

lemma stranded_prob (hb : ListBounds U k F.card θ P Q) (hu : ∀ z ∈ F, (users W z).card ≤ Δ) :
    avg (fun w : Draw (Role k) F => test (stranded W U w)) ≤
      F.card * (Δ * chance P θ F.card)^k := by
  refine (avg_union (S := F) (U := fun z w => test (∀ i ∈ univ, blocked U (users W z) i w))
    (fun _ _ _ => test_nn _) (fun _ ⟨z,hz,h⟩ => ⟨z,hz,(yes h).ge⟩)).trans ?_
  refine (sum_le_sum (fun z hz => blocked_many hb _ (hu z hz) univ)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

def obstruction (N : Finset V) (B W : Bank V r) (i : Fin k) (j : Fin r)
    (w : Draw (Role k) F) :=
  test (value w (ep i) ∈ labels (W j)) +
  lifted (rest i) (fun C => ∑ D ∈ W j, fails (B j) D C (N \ F)) w

omit [Nonempty ↥F] in
lemma fails_nn (L : Finset (Finset V)) (D C G : Finset V) :
    0 ≤ fails L D C G := by unfold fails; split <;> norm_num

omit [Nonempty ↥F] in
lemma obs_nn (N : Finset V) (B W : Bank V r) (i : Fin k) (j : Fin r)
    (w : Draw (Role k) F) : 0 ≤ obstruction N B W i j w :=
  add_nonneg (test_nn _) (mul_nonneg (test_nn _) (sum_nonneg fun _ _ => fails_nn _ _ _ _))

omit [Nonempty ↥F] in
lemma obs_out (N : Finset V) (B W : Bank V r) (i : Fin k) (j : Fin r)
    (w y : Draw (Role k) F) :
    obstruction N B W i j (splice (pair i) w y) = obstruction N B W i j w := by
  have he : value (splice (pair i) w y) (ep i) = value w (ep i) :=
    by simp [splice,value,pair,ep,mid]
  simp only [obstruction,lifted,he,block_out (other_pair i)]

lemma obs_prob (N : Finset V) (B W : Bank V r) (i : Fin k) (j : Fin r)
    (hs : 3*k-2 ≤ F.card) (hw : (labels (W j)).card ≤ m₀) :
    avg (fun w : Draw (Role k) F => obstruction N B W i j w) ≤
      (m₀:ℝ)/F.card + ∑ D ∈ W j, riskScore N (B j) D (3*k-2) F := by
  unfold obstruction
  rw [avg_add]
  refine add_le_add ((hit_label F (ep i) _).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity))) ?_
  refine (image_average F (rest i) (by rwa [card_rest]) _
    (fun _ => sum_nonneg fun _ _ => fails_nn _ _ _ _)).trans ?_
  rw [card_rest,layer_sum]
  exact le_rfl

def joint (N : Finset V) (B W : Bank V r) (U : Finset V → Bank V r)
    (w : Draw (Role k) F) :=
  ∑ i, ∑ j, obstruction N B W i j w * test (special U i j w)

lemma joint_bound (hb : ListBounds U k F.card θ P Q) (hs : 3*k-2 ≤ F.card)
    (hw : ∀ j, (labels (W j)).card ≤ m₀)
    (hr : (∑ j, ∑ D ∈ W j, riskScore N (B j) D (3*k-2) F) ≤ 2*Λ) :
    avg (fun w : Draw (Role k) F => joint N B W U w) ≤
      k * ((r*((m₀:ℝ)/F.card) + 2*Λ) * chance P θ F.card) := by
  unfold joint
  rw [avg_sum]
  have hu : (k : ℝ) = ((univ : Finset (Fin k)).card:ℝ) := by simp
  conv => rhs; rw [hu,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [avg_sum]
  refine (sum_le_sum (fun j _ => average_product (pair i) (obstruction N B W i j)
    (fun w => test (special U i j w)) _ (obs_nn _ _ _ _ _) (obs_out _ _ _ _ _)
    (special_prob hb i j))).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (chance_nn hb.pnn _ _)
  refine (sum_le_sum (fun j _ => obs_prob N B W i j hs (hw j))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add le_rfl hr

omit [Nonempty ↥F] in
lemma obs_lt {w : Draw (Role k) F} (hin : Function.Injective (value w))
    (hl : joint N B W U w < 1) (i : Fin k) (j : Fin r) (hsp : special U i j w) :
    value w (ep i) ∉ labels (W j) ∧
    ∀ D ∈ W j, ∃ S ∈ B j, block (rest i) w ⊆ S ∧ S ⊆ block (rest i) w ∪ D ∪ (N \ F) := by
  let Z := fun i j => obstruction N B W i j w * test (special U i j w)
  have hnn : ∀ i j, 0 ≤ Z i j := fun i j => mul_nonneg (obs_nn _ _ _ _ _ _) (test_nn _)
  have hu : Z i j < 1 := lt_of_le_of_lt
    ((single_le_sum (fun j' _ => hnn i j') (mem_univ j)).trans
      (single_le_sum (fun i' _ => sum_nonneg fun j' _ => hnn i' j') (mem_univ i))) hl
  have hc : (block (rest i) w).card = (rest i).card := card_image_of_injective _ hin
  unfold Z obstruction lifted at hu
  rw [yes hsp,yes hc,one_mul,mul_one] at hu
  have hf : ∀ D, 0 ≤ fails (B j) D (block (rest i) w) (N \ F) := fun _ => fails_nn _ _ _ _
  constructor
  · intro h
    rw [yes h] at hu
    exact hu.not_ge (le_add_of_nonneg_right (sum_nonneg fun D _ => hf D))
  · intro D hD
    have hsmall : fails (B j) D (block (rest i) w) (N \ F) < 1 :=
      lt_of_le_of_lt ((single_le_sum (fun D _ => hf D) hD).trans
        (le_add_of_nonneg_left (test_nn _))) hu
    unfold fails at hsmall
    split at hsmall
    · assumption
    · exact (lt_irrefl _ hsmall).elim

structure Sound (N : Finset V) (B W : Bank V r) (U : Finset V → Bank V r)
    (w : Draw (Role k) F) (owner : V → Fin k) : Prop where
  inj : Function.Injective (value w)
  short : ∀ j, ∀ J ∈ U (block (ends k) w) j, J ⊆ block (inner k) w → J.card ≤ 2
  omitEnd : ∀ i j, special U i j w → value w (ep i) ∉ labels (W j)
  witness : ∀ i j, special U i j w → ∀ D ∈ W j, ∃ S ∈ B j,
    block (rest i) w ⊆ S ∧ S ⊆ block (rest i) w ∪ D ∪ (N \ F)
  ownerOK : ∀ z ∈ F, ∀ j, special U (owner z) j w → z ∉ labels (W j)

def total (N : Finset V) (B W : Bank V r) (U : Finset V → Bank V r)
    (w : Draw (Role k) F) :=
  test (¬Function.Injective (value w)) + (∑ j, test (large U j w)) + joint N B W U w +
  test (stranded W U w)

omit [Nonempty ↥F] in
lemma sound_of_total (hk : 1 ≤ k) {w : Draw (Role k) F} (h : total N B W U w < 1) :
    ∃ owner, Sound N B W U w owner := by
  have ha := test_nn (¬Function.Injective (value w))
  have hb : 0 ≤ ∑ j, test (large U j w) := sum_nonneg fun _ _ => test_nn _
  have hc : 0 ≤ joint N B W U w := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (obs_nn _ _ _ _ _ _) (test_nn _)
  have hd := test_nn (stranded W U w)
  unfold total at h
  have hin : Function.Injective (value w) := by
    by_contra hn
    rw [yes hn] at h
    linarith
  have hj : joint N B W U w < 1 := by linarith
  have free : ¬ stranded W U w := by
    intro hs
    rw [yes hs] at h
    linarith
  have ho : ∀ z : V, ∃ i : Fin k, z ∈ F → ¬blocked U (users W z) i w := by
    intro z
    by_cases hz : z ∈ F
    · by_contra! he
      exact free ⟨z,hz,fun i _ => (he i).2⟩
    · exact ⟨⟨0,hk⟩,fun h' => (hz h').elim⟩
  choose owner howner using ho
  refine ⟨owner,hin,?_,fun i j hsp => (obs_lt hin hj i j hsp).1,
    fun i j hsp => (obs_lt hin hj i j hsp).2,?_⟩
  · intro j J hJ hsub
    by_contra! h3
    have hl : large U j w := ⟨J,mem_filter.mpr ⟨hJ,h3⟩,hsub⟩
    have ht := single_le_sum (f := fun j => test (large U j w))
      (fun _ _ => test_nn _) (mem_univ j)
    rw [yes hl] at ht
    linarith
  · intro z hz j hsp hm
    exact howner z hz ⟨j,mem_filter.mpr ⟨mem_univ _,hm⟩,hsp⟩

def expense (k r b m₀ Δ : ℕ) (θ P Q Λ : ℝ) :=
  ((3*k+1:ℕ):ℝ) * (((3*k+1:ℕ):ℝ)/b) +
  r * (Q * (((2*k+1:ℕ):ℝ)/(b*θ))^3) +
  k * ((r*((m₀:ℝ)/b) + 2*Λ) * chance P θ b) + b * (Δ * chance P θ b)^k

theorem select (hk : 1 ≤ k) (hb : ListBounds U k F.card θ P Q) (hs : 3*k-2 ≤ F.card)
    (hw : ∀ j, (labels (W j)).card ≤ m₀)
    (hu : ∀ z ∈ F, (users W z).card ≤ Δ)
    (hr : (∑ j, ∑ D ∈ W j, riskScore N (B j) D (3*k-2) F) ≤ 2*Λ)
    (he : expense k r F.card m₀ Δ θ P Q Λ < 1) :
    ∃ w : Draw (Role k) F, ∃ owner, Sound N B W U w owner := by
  have ht : avg (fun w : Draw (Role k) F => total N B W U w) < 1 := by
    refine lt_of_le_of_lt ?_ he
    unfold total expense
    rw [avg_add,avg_add,avg_add,avg_sum]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) (joint_bound hb hs hw hr))
      (stranded_prob hb hu)
    · simpa only [card_role] using collision F (Role k)
    · refine (sum_le_sum (fun j _ => large_prob hb j)).trans ?_
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  obtain ⟨w,hw'⟩ := avg_lt ht
  exact ⟨w,sound_of_total hk hw'⟩

end
end BranchingCore

end Lemmata.SpanningTreeXcLowerBound
