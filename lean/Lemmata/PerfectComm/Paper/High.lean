module

public import Lemmata.PerfectComm.Paper.Level

@[expose] public section

/-! Independent exponents for the degree threshold and the residual mass in Lemma high.
Weights here are in the original units. The parameter W is the starting mass. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {T A S R : Finset α} {w : α → ℝ}
  {W p q z : ℝ} {e k : ℕ}

def largest (w : α → ℝ) (A : Finset α) :=
  (insert 0 (A.image w)).max' (insert_nonempty ..)

lemma largest_bound (pp : 0 ≤ p) (le : ∀ a ∈ A, w a ≤ p) : largest w A ≤ p := by
  apply max'_le
  intro b hb
  rcases mem_insert.mp hb with rfl | inside
  · exact pp
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp inside
    exact le a ha

lemma largest_nonneg (w : α → ℝ) (A : Finset α) : 0 ≤ largest w A :=
  le_max' _ _ (mem_insert_self ..)

lemma hot_atom (nn : NN w) (sp : Sparse G w T p) (pq : 0 < q) (qp : q ≤ p) :
    largest w (hot G w T q) ≤ p := by
  apply largest_bound (pq.le.trans qp)
  intro x hx
  obtain ⟨y,hy,xy⟩ := pos_nbr (pq.trans (mem_filter.mp hx).2)
  have sub : {x} ⊆ nbr G T y := singleton_subset_iff.mpr (mem_nbr.mpr ⟨(mem_filter.mp hx).1,xy.symm⟩)
  simpa only [Weighted.mass,sum_singleton] using (nn.mono sub).trans (sp y hy)

namespace Index

def Entry (G : SimpleGraph α) (w : α → ℝ) (T : Finset α) (q z : ℝ) (U : Finset α) :=
  ∃ R Z, Weighted.mass w Z ≤ z ∧ (R = ∅ ∨ ∃ a ∈ T, High.Rooted G w T z a R) ∧
    U = (R ∪ Z) ∩ hot G w T q

variable [Fintype α] [StabGen.Labels α]

def family (G : SimpleGraph α) (w : α → ℝ) (W : ℝ) (T : Finset α) (e k : ℕ) :=
  let A := hot G w T (W/2^e)
  let S := Dom.greedy G w A T (k*2^e)
  let Z := A \ shadow G T S
  let L := insert ∅ (S.biUnion (High.root G w (W/2^k) (2^k) T S))
  L.image fun R => (R ∪ Z) ∩ A

omit [Fintype α] in
lemma leftover (G : SimpleGraph α) (e k : ℕ) (nn : NN w) (cap : Weighted.mass w T ≤ W) :
    let A := hot G w T (W/2^e)
    let S := Dom.greedy G w A T (k*2^e)
    Weighted.mass w (A \ shadow G T S) ≤ W/2^k := by
  intro A S
  have tau : (1:ℝ)/2^e ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hi (x) (hx : x ∈ A) : (1/2^e)*Weighted.mass w T < deg G w T x := by
    refine lt_of_le_of_lt ?_ (mem_filter.mp hx).2
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right cap (by positivity)
  have enough : (k:ℝ) ≤ ((k*2^e:ℕ):ℝ) * (1/2^e) := by
    push_cast
    exact le_of_eq (by field_simp)
  have left := Dom.cover nn nn (by positivity) tau hi enough
  exact (nn.mono (sdiff_subset_sdiff le_rfl (shadow_mono G (hot_sub ..) (le_refl S)))).trans
    (left.trans (div_le_div_of_nonneg_right ((nn.mono (hot_sub ..)).trans cap) (by positivity)))

omit [Fintype α] [StabGen.Labels α] in
lemma root_covers {K : Finset α} (hk : G.IsClique (K : Set α)) :
    K ∩ shadow G T S = ∅ ∨ ∃ a ∈ S, K ∩ shadow G T S ⊆ High.fromRoot G T S a := by
  rcases (K ∩ shadow G T S).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact .inl h
  obtain ⟨xk,xs⟩ := mem_inter.mp hx
  obtain ⟨xt,a,aa,ax⟩ := mem_shadow.mp xs
  refine .inr ⟨a,aa,?_⟩
  intro y hy
  obtain ⟨yk,ys⟩ := mem_inter.mp hy
  obtain ⟨yt,z,zs,zy⟩ := mem_shadow.mp ys
  by_cases eq : x = y
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_nbr.mpr ⟨yt,eq ▸ ax⟩))))
  · have hz : z ∈ High.reach G T S a :=
      mem_filter.mpr ⟨zs,x,xt,y,yt,ax,hk xk yk eq,zy.symm⟩
    exact mem_union.mpr (.inr (mem_shadow.mpr ⟨yt,z,hz,zy⟩))

theorem family_ok (no : NoOddHole G) (nn : NN w) (pw : 0 < W) (cap : Weighted.mass w T ≤ W)
    (e : ℕ) (hk : 1 ≤ k) :
    Menu G (Entry G w T (W/2^e) (W/2^k)) (hot G w T (W/2^e)) (2^H e k)
      (family G w W T e k) := by
  let A := hot G w T (W/2^e)
  let S := Dom.greedy G w A T (k*2^e)
  let Z := A \ shadow G T S
  let root := High.root G w (W/2^k) (2^k) T S
  let L := insert ∅ (S.biUnion root)
  have left : Weighted.mass w Z ≤ W/2^k := leftover G e k nn cap
  have sub : S ⊆ T := (Dom.size ..).1
  have sz : S.card ≤ k*2^e := (Dom.size ..).2
  have budget : Weighted.mass w T ≤ ((2^k:ℕ):ℝ)*(W/2^k) := cap.trans_eq (by push_cast; field_simp)
  have each (a : α) : Menu G (High.Rooted G w T (W/2^k) a) (High.fromRoot G T S a)
      ((Border.choices (k*2^e) (2^k))^3) (root a) :=
    High.root_count (fun _ hub => Core.excludes_of_connected no (connected_of_hub hub))
      nn (by positivity) budget sub sz
  change Menu _ _ _ _ (L.image fun R => (R ∪ Z) ∩ A)
  refine ⟨?_,?_,?_⟩
  · apply card_image_le.trans
    apply (card_insert_le ..).trans
    apply le_trans _ (high_choices e hk)
    rw [Nat.add_comm _ 1]
    exact Nat.add_le_add_left ((card_flat (fun i _ => (each i).size)).trans
      (Nat.mul_le_mul_right _ sz)) _
  · intro U hu
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hu
    refine ⟨R,Z,left,?_,rfl⟩
    rcases mem_insert.mp hr with empty | hl
    · exact .inl empty
    obtain ⟨a,ha,hr⟩ := mem_biUnion.mp hl
    exact .inr ⟨a,sub ha,(each a).good R hr⟩
  · intro K hk'
    have hit : ∃ R ∈ L, K ∩ shadow G T S ⊆ R := by
      rcases root_covers hk' (T:=T) (S:=S) with empty | ⟨a,ha,sub⟩
      · exact ⟨_,mem_insert_self ..,empty.le⟩
      obtain ⟨R,hr,kr⟩ := (each a).hit K hk'
      exact ⟨R,mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,hr⟩),
        (subset_inter inter_subset_left sub).trans kr⟩
    obtain ⟨R,hr,core⟩ := hit
    refine ⟨_,mem_image_of_mem _ hr,subset_inter ?_ inter_subset_right⟩
    intro x hx
    obtain ⟨xk,xa⟩ := mem_inter.mp hx
    apply mem_union.mpr
    by_cases xs : x ∈ shadow G T S
    · exact .inl (core (mem_inter.mpr ⟨xk,xs⟩))
    · exact .inr (mem_sdiff.mpr ⟨xa,xs⟩)

omit [Fintype α] [StabGen.Labels α] in
lemma part_mass (nn : NN w) (sp : Sparse G w T p) (le : 2*z ≤ p)
    {X} (part : Border.Part G w T z X) : Weighted.mass w X ≤ p := by
  rcases part.2 with small | ⟨v,hv,sub⟩
  · exact small.trans le
  · exact (nn.mono sub).trans (sp _ hv)

omit [Fintype α] [StabGen.Labels α] in
lemma entry_mass (nn : NN w) (sp : Sparse G w T p) (pp : 0 ≤ p) (le : 2*z ≤ p)
    {U} (entry : Entry G w T q z U) :
    U ⊆ hot G w T q ∧ Weighted.mass w U ≤ 10*p + z + largest w (hot G w T q) := by
  obtain ⟨R,Z,small,root,rfl⟩ := entry
  refine ⟨inter_subset_right,?_⟩
  let A := hot G w T q
  have main : Weighted.mass w (R ∩ A) ≤ 10*p + largest w A := by
    rcases root with rfl | ⟨a,at',X,⟨L,sl,parts,rfl⟩,rfl⟩
    · simp only [empty_inter,Weighted.mass,sum_empty]
      exact add_nonneg (by positivity) (largest_nonneg w A)
    have full : Weighted.mass w (L.biUnion id) ≤ 9*p := by
      have size : (L.card:ℝ) ≤ 9 := by exact_mod_cast sl
      exact (mass_union_le (I:=L) (f:=id) nn (fun i hi =>
        part_mass nn sp le (parts i hi))).trans (mul_le_mul_of_nonneg_right size pp)
    have atom : Weighted.mass w ({a} ∩ A) ≤ largest w A := by
      by_cases ha : a ∈ A
      · rw [inter_eq_left.mpr (singleton_subset_iff.mpr ha)]
        simpa only [Weighted.mass,sum_singleton] using
          (show w a ≤ largest w A from le_max' _ _ (mem_insert_of_mem (mem_image_of_mem w ha)))
      · rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr ha)]
        simpa only [Weighted.mass,sum_empty] using largest_nonneg w A
    rw [union_inter_distrib_right,union_inter_distrib_right]
    apply (nn.join ..).trans
    have d : Weighted.mass w (nbr G T a ∩ A) ≤ p := (nn.mono inter_subset_left).trans (sp _ at')
    have f := (nn.mono (inter_subset_left (s₂:=A))).trans full
    linarith only [f,d,atom,nn.join ({a} ∩ A) (nbr G T a ∩ A)]
  rw [union_inter_distrib_right]
  apply (nn.join ..).trans
  have sub : Weighted.mass w (Z ∩ A) ≤ z := (nn.mono inter_subset_left).trans small
  change Weighted.mass w (R ∩ A) + Weighted.mass w (Z ∩ A) ≤ 10*p + z + largest w A
  linarith

end Index

/-- Lemma high, in starting units. Dividing by W gives the paper's normalized
bound 10 p + 2⁻ᵏ + γ, including the sharper root term. -/
theorem high [Fintype α] (no : NoOddHole G) (nn : NN w) (pw : 0 < W)
    (cap : Weighted.mass w T ≤ W) (sp : Sparse G w T p) (hk : 1 ≤ k)
    (small : W/2^e ≤ p) (prec : 2*(W/2^k) ≤ p) :
    (let A := hot G w T (W/2^e)
     10*p + W/2^k + largest w A ≤ 12*p ∧
       ∃ L, Menu G (fun U => U ⊆ A ∧ Weighted.mass w U ≤ 10*p + W/2^k + largest w A) A (2^H e k) L) := by
  let := finiteLabels α
  have pq : 0 < W/2^e := by positivity
  intro A
  have bound : largest w A ≤ p := hot_atom nn sp pq small
  exact ⟨by linarith,_,(Index.family_ok no nn pw cap e hk).mono le_rfl le_rfl
    (fun _ => Index.entry_mass nn sp (pq.le.trans small) prec)⟩
end Lemmata.PerfectComm.Paper
