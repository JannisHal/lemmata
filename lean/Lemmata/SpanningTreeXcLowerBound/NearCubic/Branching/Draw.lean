module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Prune

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Independent uniform assignments of labels to positions. The estimates will
pay separately for repeated labels, so there is no independence claim after
conditioning on a collision-free draw.
-/

namespace BranchingDraw
open Finset
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω] {ι : Type} {f g : Ω → ℝ}

def avg (f : Ω → ℝ) := (∑ x, f x) / Fintype.card Ω

def test (P : Prop) : ℝ := if P then 1 else 0
lemma test_nn (P : Prop) : 0 ≤ test P := by unfold test; split <;> norm_num
lemma test_le (P : Prop) : test P ≤ 1 := by unfold test; split <;> norm_num
lemma yes {P : Prop} (h : P) : test P = 1 := ite_eq_left h
lemma no {P : Prop} (h : ¬P) : test P = 0 := ite_eq_right h

lemma avg_mono (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

lemma avg_nn (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg (fun x _ => h x)) (by positivity)

lemma avg_const [Nonempty Ω] (a : ℝ) : avg (fun _ : Ω => a) = a := by
  have h : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [avg,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma avg_sum (S : Finset ι) (U : ι → Ω → ℝ) :
    avg (fun x => ∑ i ∈ S, U i x) = ∑ i ∈ S, avg (U i) := by
  unfold avg
  rw [sum_comm,sum_div]

lemma avg_scale (a : ℝ) (f : Ω → ℝ) : avg (fun x => a * f x) = a * avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

lemma avg_post (a : ℝ) (f : Ω → ℝ) : avg (fun x => f x * a) = avg f * a := by
  rw [avg,avg,← sum_mul,div_mul_eq_mul_div]

lemma avg_add (f g : Ω → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma avg_lt [Nonempty Ω] {a : ℝ} (hle : avg f < a) : ∃ x, f x < a := by
  by_contra! h
  exact hle.not_ge ((avg_const a).ge.trans (avg_mono h))

lemma avg_swap (f : Ω → ℝ) (e : Equiv.Perm Ω) :
    avg (fun x => f (e x)) = avg f := by
  rw [avg, avg, Equiv.sum_comp e f]

lemma avg_prod (U : Ω × Ω → ℝ) :
    avg U = avg (fun x => avg (fun y => U (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div]

lemma avg_union {S : Finset ι} {P : Ω → Prop} {U : ι → Ω → ℝ}
    (hn : ∀ i ∈ S, ∀ x, 0 ≤ U i x)
    (hh : ∀ x, P x → ∃ i ∈ S, 1 ≤ U i x) :
    avg (fun x => test (P x)) ≤ ∑ i ∈ S, avg (U i) := by
  rw [← avg_sum]
  apply avg_mono
  intro x
  by_cases h : P x
  · obtain ⟨i,hi,hix⟩ := hh x h
    exact ((test_le _).trans hix).trans (single_le_sum (fun j hj => hn j hj x) hi)
  · rw [no h]
    exact sum_nonneg (fun j hj => hn j hj x)

variable {V R : Type} [DecidableEq V] [DecidableEq R] [Fintype R] {F : Finset V}

abbrev Draw (R : Type) (F : Finset V) := R → ↥F

def value (x : Draw R F) (i : R) : V := (x i).val

def block (S : Finset R) (x : Draw R F) : Finset V := S.image (value x)

def splice (S : Finset R) (x y : Draw R F) : Draw R F :=
  fun i => if i ∈ S then y i else x i

omit [DecidableEq V] in
lemma avg_resample [Nonempty ↥F] (S : Finset R) (f : Draw R F → ℝ) :
    avg f = avg (fun x => avg (fun y => f (splice S x y))) := by
  let swap : Draw R F × Draw R F → Draw R F × Draw R F :=
    fun p => (splice S p.1 p.2, splice S p.2 p.1)
  have hi : Function.Involutive swap := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [swap,splice,h]
  let e := hi.toPerm
  have hs := avg_swap (fun p : Draw R F × Draw R F => f p.1) e
  rw [avg_prod,avg_prod] at hs
  have apply_e : ∀ x y, (e (x,y)).1 = splice S x y := fun _ _ => rfl
  simpa only [avg_const,apply_e] using hs.symm

omit [DecidableEq V] in
lemma average_product [Nonempty ↥F] (S : Finset R)
    (f g : Draw R F → ℝ) (u : ℝ) (hf : ∀ x, 0 ≤ f x)
    (hkeep : ∀ x y, f (splice S x y) = f x)
    (hnew : ∀ x, avg (fun y => g (splice S x y)) ≤ u) :
    avg (fun x => f x * g x) ≤ avg f * u := by
  rw [avg_resample S, ← avg_post]
  apply avg_mono
  intro x
  simp_rw [hkeep, avg_scale]
  exact mul_le_mul_of_nonneg_left (hnew x) (hf x)

end
end BranchingDraw

namespace BranchingDraw
open Finset BranchingLayer
open scoped Classical
noncomputable section
variable {V R : Type} [DecidableEq V] [DecidableEq R] [Fintype R]
  {F : Finset V} {S T : Finset R} {i : R}

omit [Fintype R] [DecidableEq R] in
lemma block_sub (S : Finset R) (x : Draw R F) : block S x ⊆ F := by
  intro v h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (x i).property

omit [Fintype R] in
lemma block_out (h : Disjoint S T) (x y : Draw R F) : block S (splice T x y) = block S x := by
  apply image_congr
  intro i hi
  simp [value,splice,disjoint_left.mp h hi]

omit [Fintype R] in
lemma block_in (h : S ⊆ T) (x y : Draw R F) : block S (splice T x y) = block S y := by
  apply image_congr
  intro i hi
  simp [value,splice,h hi]

variable [Nonempty ↥F]

omit [DecidableEq V] in
lemma marginal (i : R) (a : ↥F) :
    avg (fun x : Draw R F => test (x i = a)) = 1/(F.card : ℝ) := by
  have hEq : ∀ b : ↥F, avg (fun x : Draw R F => test (x i = b)) =
      avg (fun x : Draw R F => test (x i = a)) := by
    intro b
    let e : Equiv.Perm (Draw R F) := Equiv.arrowCongr (Equiv.refl R) (Equiv.swap a b)
    rw [← avg_swap (fun x : Draw R F => test (x i = b)) e]
    congr 1
    funext x
    have h : e x i = b ↔ x i = a := by
      change Equiv.swap a b (x i) = b ↔ _
      exact ⟨fun h' => (Equiv.swap a b).injective (h'.trans (Equiv.swap_apply_left a b).symm),
        fun h' => by rw [h',Equiv.swap_apply_left]⟩
    exact congrArg test (propext h)
  have htot : (∑ b : ↥F, avg (fun x : Draw R F => test (x i = b))) = 1 := by
    rw [← avg_sum (U := fun (b : ↥F) (x : Draw R F) => test (x i = b))]
    have he : ∀ x : Draw R F, (∑ b : ↥F, test (x i = b)) = 1 := by
      intro x
      rw [sum_eq_single_of_mem (x i) (mem_univ _)]
      · exact yes rfl
      · exact fun b _ h => no (Ne.symm h)
    simp_rw [he]
    exact avg_const _
  rw [sum_congr rfl (fun b _ => hEq b), sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at htot
  have hF : 0 < (F.card:ℝ) := by
    exact_mod_cast (show 0 < F.card by rw [← Fintype.card_coe]; exact Fintype.card_pos)
  exact (eq_div_iff hF.ne').mpr ((mul_comm ..).trans htot)

omit [DecidableEq V] in
lemma single (F : Finset V) [Nonempty ↥F] (i : R) (v : V) :
    avg (fun x : Draw R F => test (value x i = v)) ≤ 1/(F.card : ℝ) := by
  by_cases hv : v ∈ F
  · let a : ↥F := ⟨v,hv⟩
    rw [← marginal i a]
    apply avg_mono
    intro x
    have heq : value x i = v ↔ x i = a := by
      change (x i).val = a.val ↔ x i = a
      exact Subtype.ext_iff.symm
    rw [heq]
  · have heq : ∀ x : Draw R F, test (value x i = v) = 0 :=
      fun x => no (fun h => hv (h ▸ (show value x i ∈ F from (x i).property)))
    simp_rw [heq,avg_const]
    positivity

lemma label_bound (F : Finset V) [Nonempty ↥F] (S : Finset R) (J : Finset V) :
    avg (fun x : Draw R F => test (J ⊆ block S x)) ≤
       (S.card.descFactorial J.card : ℝ) / (F.card:ℝ)^J.card := by
  induction J using Finset.induction_on generalizing S with
  | empty =>
    have he : ∀ x : Draw R F, test (∅ ⊆ block S x) = 1 := fun _ => yes (empty_subset _)
    simp only [he,avg_const,card_empty,Nat.descFactorial_zero,Nat.cast_one,pow_zero,div_one]
    exact le_rfl
  | @insert v J hv ih =>
    let U := fun (i : R) (x : Draw R F) =>
      test (J ⊆ block (S.erase i) x) * test (value x i = v)
    have hu : ∀ i ∈ S, ∀ x, 0 ≤ U i x :=
      fun _ _ _ => mul_nonneg (test_nn _) (test_nn _)
    have hex : ∀ x : Draw R F, insert v J ⊆ block S x → ∃ i ∈ S, 1 ≤ U i x := by
      intro x h
      have h' := insert_subset_iff.mp h
      obtain ⟨i,hi,he⟩ := mem_image.mp h'.1
      have hsub : J ⊆ block (S.erase i) x := by
        intro u hu
        obtain ⟨j,hj,huj⟩ := mem_image.mp (h'.2 hu)
        have hne : j ≠ i := by
          intro hji
          subst j
          have huv : u = v := huj.symm.trans he
          exact hv (huv ▸ hu)
        exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hne,hj⟩,huj⟩
      exact ⟨i,hi,by unfold U; rw [yes he,yes hsub,one_mul]⟩
    refine (avg_union hu hex).trans ?_
    have hstep : ∀ i ∈ S, avg (U i) ≤
        ((S.card-1).descFactorial J.card : ℝ) / (F.card:ℝ)^J.card * (1/(F.card:ℝ)) := by
      intro i hi
      have hmain := average_product ({i} : Finset R)
        (fun x : Draw R F => test (J ⊆ block (S.erase i) x))
        (fun x => test (value x i = v)) (1/(F.card:ℝ)) (fun _ => test_nn _) (by
          intro x y
          rw [block_out (by simp : Disjoint (S.erase i) {i})]) (by
          intro x
          have heq : ∀ y : Draw R F, value (splice {i} x y) i = value y i := by
            intro y
            simp [value,splice]
          simp_rw [heq]
          exact single F i v)
      have hprev := ih (S.erase i)
      rw [card_erase_of_mem hi] at hprev
      exact hmain.trans (mul_le_mul_of_nonneg_right hprev (by positivity))
    refine (sum_le_sum hstep).trans ?_
    rw [sum_const,nsmul_eq_mul,card_insert_of_notMem hv]
    cases he : S.card with
    | zero => simp
    | succ n =>
      rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.succ_sub_one, pow_succ]
      exact le_of_eq (by ring)

end
end BranchingDraw

namespace BranchingDraw
open Finset BranchingLayer
open scoped Classical
noncomputable section
variable {V R : Type} [DecidableEq V] [DecidableEq R] [Fintype R]
  {F : Finset V} [Nonempty ↥F] {S T : Finset R} {i : R}

omit [DecidableEq V] in
lemma card_pos_F (F : Finset V) [Nonempty ↥F] : 0 < (F.card : ℝ) := by
  exact_mod_cast (show 0 < F.card by rw [← Fintype.card_coe]; exact Fintype.card_pos)

lemma full_image_probability (F : Finset V) [Nonempty ↥F] (S : Finset R)
    {C : Finset V} (hc : C.card = S.card) :
    avg (fun x : Draw R F => test (C ⊆ block S x)) ≤
        1 / (F.card.choose S.card : ℝ) ∨ F.card < S.card := by
  by_cases h : S.card ≤ F.card
  · left
    have hn := card_pos_F F
    have hle := Nat.descFactorial_le_pow F.card S.card
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hle
    refine (label_bound F S C).trans ?_
    rw [hc,Nat.descFactorial_self, div_le_div_iff₀ (by positivity)
      (show 0 < (F.card.choose S.card:ℝ) by exact_mod_cast Nat.choose_pos h), one_mul]
    exact_mod_cast hle
  · exact Or.inr (by omega)

def lifted (S : Finset R) (g : Finset V → ℝ) (x : Draw R F) :=
    test ((block S x).card = S.card) * g (block S x)

theorem image_average (F : Finset V) [Nonempty ↥F] (S : Finset R)
    (hs : S.card ≤ F.card) (g : Finset V → ℝ) (hg : ∀ J, 0 ≤ g J) :
    avg (lifted (F := F) S g) ≤ layer F S.card g := by
  let U := fun (C : Finset V) (x : Draw R F) => g C * test (C ⊆ block S x)
  have hpoint : ∀ x : Draw R F, lifted S g x ≤ ∑ C ∈ F.powersetCard S.card, U C x := by
    intro x
    have hn : ∀ C ∈ F.powersetCard S.card, 0 ≤ U C x :=
      fun C _ => mul_nonneg (hg C) (test_nn _)
    unfold lifted
    by_cases hc : (block S x).card = S.card
    · have hb := mem_powersetCard.mpr ⟨block_sub S x,hc⟩
      refine le_trans ?_ (single_le_sum hn hb)
      unfold U
      rw [yes hc,yes (Subset.refl _),one_mul,mul_one]
    · rw [no hc,zero_mul]
      exact sum_nonneg hn
  refine (avg_mono hpoint).trans ?_
  rw [avg_sum,layer,sum_div]
  apply sum_le_sum
  intro C hc
  unfold U
  rw [avg_scale,div_eq_mul_one_div (g C)]
  exact mul_le_mul_of_nonneg_left ((full_image_probability F S
    (mem_powersetCard.mp hc).2).resolve_right (not_lt.mpr hs)) (hg C)

omit [DecidableEq V] in
lemma hit_label (F : Finset V) [Nonempty ↥F] (i : R) (P : Finset V) :
    avg (fun x : Draw R F => test (value x i ∈ P)) ≤ (P.card:ℝ)/F.card := by
  refine (avg_union (U := fun v x => test (value x i = v))
    (S := P) (fun _ _ _ => test_nn _) (fun x h => ⟨_,h,(yes rfl).ge⟩)).trans ?_
  refine (sum_le_sum (fun v _ => single F i v)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one_div]

lemma one_repeat (F : Finset V) [Nonempty ↥F] (i : R) :
    avg (fun x : Draw R F => test (value x i ∈ block (univ.erase i) x)) ≤
       (Fintype.card R:ℝ)/F.card := by
  rw [avg_resample {i}]
  conv => rhs; rw [← avg_const (Ω := Draw R F) ((Fintype.card R : ℝ) / F.card)]
  apply avg_mono
  intro x
  have hdis : Disjoint (univ.erase i) ({i} : Finset R) := by simp
  have he : ∀ y : Draw R F, value (splice {i} x y) i = value y i :=
    fun y => by simp [value,splice]
  simp_rw [block_out hdis,he]
  refine (hit_label F i _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast (show (block (univ.erase i) x).card ≤ Fintype.card R from
    card_image_le.trans (card_le_univ _))

theorem collision (F : Finset V) [Nonempty ↥F] (R : Type) [Fintype R] [DecidableEq R] :
    avg (fun x : Draw R F => test (¬Function.Injective (value x))) ≤
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ)/F.card) := by
  let U := fun (i : R) (x : Draw R F) => test (value x i ∈ block (univ.erase i) x)
  have h : ∀ x : Draw R F, ¬Function.Injective (value x) → ∃ i ∈ univ, 1 ≤ U i x := by
    intro x hn
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,hi⟩ := hn
    refine ⟨j,mem_univ _,(yes ?_).ge⟩
    exact mem_image.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,hij⟩
  refine (avg_union (U := U) (fun _ _ _ => test_nn _) h).trans ?_
  refine (sum_le_sum (fun i _ => one_repeat F i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]

end
end BranchingDraw

end Lemmata.SpanningTreeXcLowerBound
