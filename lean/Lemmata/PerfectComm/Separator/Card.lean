module

public import Lemmata.PerfectComm.Separator.Basic

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V A : Type} [Finite V] [Finite A]

def small (S : Set V) (k : ℕ) : Set (Set V) :=
  {D | D ⊆ S ∧ D.ncard ≤ k}

lemma small_bound (S : Set V) (k : ℕ) :
    (small S k).ncard ≤ (S.ncard+1)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply (Set.ncard_le_one (small S 0).toFinite).mpr
    intro x hx y hy
    have e (z : Set V) (hz : z ∈ small S 0) : z = ∅ :=
      (Set.ncard_eq_zero z.toFinite).mp (Nat.eq_zero_of_le_zero hz.2)
    exact (e x hx).trans (e y hy).symm
  | succ k ih =>
    let f : V × Set V → Set V := fun x => insert x.1 x.2
    have sub : small S (k+1) ⊆ small S k ∪ f '' (S ×ˢ small S k) := by
      intro D hD
      rcases D.eq_empty_or_nonempty with hd|⟨x,hx⟩
      · exact .inl ⟨hD.1,by simp [hd]⟩
      right
      have ck : (D \ {x}).ncard ≤ k := by
        rw [Set.ncard_sdiff_singleton_of_mem hx]
        exact Nat.sub_le_iff_le_add.mpr hD.2
      exact ⟨(x,D \ {x}),⟨hD.1 hx,Set.sdiff_subset.trans hD.1,ck⟩,
        Set.insert_sdiff_self_of_mem hx⟩
    refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)
    refine (Nat.add_le_add ih (Set.ncard_image_le (Set.toFinite _))).trans ?_
    rw [Set.ncard_prod,pow_succ]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left S.ncard ih) _).trans_eq (by ring)

omit [Finite V] in
lemma ncard_union {s t : Set V} {a b : ℕ} (h : s.ncard ≤ a) (g : t.ncard ≤ b) :
    (s ∪ t).ncard ≤ a+b :=
  (Set.ncard_union_le _ _).trans (Nat.add_le_add h g)

omit [Finite A] in
lemma ncard_image {s : Set V} {a : ℕ} (f : V → A) (h : s.ncard ≤ a) :
    (f '' s).ncard ≤ a :=
  (Set.ncard_image_le (Set.toFinite _)).trans h

omit [Finite A] in
lemma ncard_range (f : V → A) : (Set.range f).ncard ≤ Nat.card V := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans_eq (Set.ncard_univ V)

omit [Finite A] in
lemma ncard_biUnion (s : Set V) (f : V → Set A) (a : ℕ)
    (h : ∀ i ∈ s, (f i).ncard ≤ a) :
    (⋃ i ∈ s, f i).ncard ≤ s.ncard * a := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert x s nx _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem nx,add_mul,one_mul,add_comm]
    exact ncard_union (h x (Set.mem_insert _ _))
      (ih fun i hi => h i (Set.mem_insert_of_mem _ hi))

omit [Finite V] in
lemma ncard_pair (x y : V) : ({x,y} : Set V).ncard ≤ 2 := by
  simpa using Set.ncard_insert_le x ({y} : Set V)

omit [Finite V] in
lemma ncard_triple (x y z : V) : ({x,y,z} : Set V).ncard ≤ 3 :=
  (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (ncard_pair _ _))

end Lemmata.PerfectComm.Separator
