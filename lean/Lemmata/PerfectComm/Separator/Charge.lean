module

public import Lemmata.PerfectComm.Separator.Second

/-! From reference labels to private vertices; deterministic end of the argument. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator.Fast
open Classical
variable {V A : Type} {G : SimpleGraph V} {s : Survey G A} {B H J : Set A}
    {i : A} {F : SimpleGraph (V ⊕ B)} [Finite V] [Finite A]

lemma expand (f : Fits s B F) (par : Parity G) (pf : Parity F)
    (subH : H ⊆ B) (hom : Hom s H) (ref : Ref s H J)
    (hi : i ∈ H) (out : i ∉ J) (avoid : ∀ C ∈ late G s.L J, ¬Sep (s.q i) C)
    {W : Set V} (w : W ∈ blocks G s.L J) (sub : W ⊆ s.L i) :
    ∃ u ∈ (s.q i).S, ∃ v ∈ (s.q i).S, W ⊆ zone G (s.L '' J) u v := by
  let T := (s.q i).S ∩ Common G W
  let D := {j ∈ J | ¬W ⊆ s.L j}
  have read := read_prefix par avoid w sub
  have hitAll (Y) (y : Y ∈ labels s.L J) (yes : One (s.q i) 1 Y) : ∃ t ∈ T, t ∈ Y := by
    have av : ∀ C ∈ finishCuts G (Common G W ∩ Y), ¬Sep (s.q i) C :=
      fun C hc => avoid C (Set.mem_iUnion₂.mpr ⟨W,w,.inr (Set.mem_iUnion₂.mpr ⟨_,y,hc⟩)⟩)
    obtain ⟨t,ht,tw,ty⟩ := hits_both read yes av
    exact ⟨t,⟨ht,tw⟩,ty⟩
  have non : T.Nonempty := by
    obtain ⟨t,ht,_⟩ := hitAll _ (Set.mem_insert _ _) (s.top i).2
    exact ⟨t,ht⟩
  have h (j) (hj : j ∈ D) : ∃ t ∈ T, t ∈ s.L j := by
    have ne : i ≠ j := by rintro rfl; exact out hj.1
    have jh := ref.sub hj.1
    exact hitAll _ (.inr (Set.mem_image_of_mem _ hj.1)) (s.edge i j ne (hom _ jh _ hi ne.symm)).2
  have lam : Lam T D (fun j x => x ∈ s.L j) := by
    intro a ha b hb
    exact f.lam pf subH hom (block_ac w) ((s.q i).stable.mono Set.inter_subset_left)
      Set.inter_subset_right (i:=a) (j:=b) ⟨ref.sub ha.1,ha.2⟩ ⟨ref.sub hb.1,hb.2⟩
  obtain ⟨u,hu,v,hv,cover⟩ := lam.two non h
  refine ⟨u,hu.1,v,hv.1,fun x hx => ⟨(hu.2 x hx).symm,(hv.2 x hx).symm,?_⟩⟩
  rintro _ ⟨j,hj,rfl⟩ xn
  exact cover j ⟨hj,fun le => xn (le hx)⟩

lemma winner (f : Fits s B F) (par : Parity G) (pf : Parity F) (five : NoFive F)
    (subH : H ⊆ B) (hom : Hom s H) (ref : Ref s H J)
    (hi : i ∈ H) (out : i ∉ J) (avoid : ∀ C ∈ late G s.L J, ¬Sep (s.q i) C) :
    HasWitness s i := by
  intro C partC
  let good := fun X => ∃ u ∈ (s.q i).S, ∃ v ∈ (s.q i).S, X ⊆ zone G (s.L '' J) u v
  have all : good C := by
    refine partC.ac.grow good ?_ ?_
    · intro x hx
      exact expand f par pf subH hom ref hi out avoid (.inl ⟨x,rfl⟩)
        (Set.singleton_subset_iff.mpr (partC.sub hx))
    · rintro X _ xa ⟨u,hu,v,hv,le⟩ y hy ny x hx no
      have sub : insert y (zone G (s.L '' J) u v) ⊆ s.L i :=
        Set.insert_subset (partC.sub hy) (f.inside five subH hom ref hi hu hv)
      obtain ⟨pc,py⟩ := part_spec G (Set.mem_insert y (zone G (s.L '' J) u v))
      have inc := pc.covers (xa.add hx ny no) (Set.insert_subset_insert le)
        py (Set.mem_insert _ _)
      obtain ⟨a,ha,b,hb,h⟩ := expand f par pf subH hom ref hi out avoid (.inr ⟨(u,v,y),rfl⟩)
        (pc.sub.trans sub)
      exact ⟨a,ha,b,hb,inc.trans h⟩
  obtain ⟨u,hu,_,_,le⟩ := all
  exact ⟨u,hu,fun _ hx => (le hx).1⟩

def removed (q : A → Input G) (L : A → Set V) (J : Set A) :=
  {i | i ∉ J ∧ ∃ C ∈ late G L J, Sep (q i) C}

def SparseLoss (q : A → Input G) (L : A → Set V) (r : ℕ) :=
  ∀ J, J.ncard ≤ Nat.card V^2 / 2 → (removed q L J).ncard ≤ J.ncard+r

lemma SparseLoss.restrict {q : A → Input G} {L : A → Set V} {r : ℕ}
    (h : SparseLoss q L r) (D : Set A) :
    SparseLoss (fun i : D => q i) (fun i : D => L i) r := by
  intro J sz
  have eq : L '' (Subtype.val '' J) = (fun i : D => L i) '' J := Set.image_image _ _ _
  have same : late G L (Subtype.val '' J) = late G (fun i : D => L i) J := by
    unfold late blocks lateBlock labels
    rw [eq]
  have e := Set.ncard_image_of_injective J Subtype.val_injective
  have le := h (Subtype.val '' J) (e.le.trans sz)
  rw [e] at le
  refine le_trans ?_ le
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨i,⟨out,C,hc,sep⟩,rfl⟩
  exact ⟨fun ⟨j,hj,he⟩ => out (Subtype.val_injective he ▸ hj),C,same.symm ▸ hc,sep⟩

lemma hom_size {r : ℕ} (f : Fits s B F) (vg : Volume G) (vf : Volume F)
    (loss : SparseLoss s.q s.L r) (sub : H ⊆ B) (hom : Hom s H) :
    H.ncard ≤ (edges G).ncard+r+Nat.card V := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite B
  obtain ⟨J,ref,sj⟩ := references s H
  let I := H \ (J ∪ removed s.q s.L J)
  have ih : I ⊆ H := Set.sdiff_subset
  have bd : I.ncard ≤ Nat.card V := by
    refine s.private_bound (fun i hi j hj => hom i (ih hi) j (ih hj)) ?_
    intro i hi
    have out : i ∉ J := fun h => hi.2 (.inl h)
    exact winner f (OddHoleFree.parity vg.dual.odd) (OddHoleFree.parity vf.dual.odd)
      vf.odd.five sub hom ref (ih hi) out (fun C hc e => hi.2 (.inr ⟨out,C,hc,e⟩))
  have le : H ⊆ I ∪ (J ∪ removed s.q s.L J) := by
    intro i hi
    by_cases h : i ∈ J ∪ removed s.q s.L J
    · exact .inr h
    · exact .inl ⟨hi,h⟩
  have l := loss J (by have := edge_sum G; omega)
  exact (Set.ncard_le_ncard le).trans ((ncard_union bd (ncard_union le_rfl l)).trans (by omega))

end Lemmata.PerfectComm.Separator.Fast
