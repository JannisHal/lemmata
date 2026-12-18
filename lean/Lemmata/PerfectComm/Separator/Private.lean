module

public import Lemmata.PerfectComm.Separator.Survey
public import Lemmata.PerfectComm.Separator.Components

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V A : Type} {G : SimpleGraph V} (s : Survey G A) {I : Set A}

def HasWitness (s : Survey G A) (i : A) :=
  ∀ C, IsPart G (s.L i) C → ∃ z ∈ (s.q i).S, ∀ x ∈ C, G.Adj z x

lemma Survey.transfer {i j : A} (ne : i ≠ j) (one : s.e i j)
    {z : V} (h : ∀ x ∈ (s.q j).S ∩ s.L i, G.Adj z x) : z ∈ s.L j := by
  by_contra no
  obtain ⟨x,hx,xl,_,n,_⟩ := s.ok j (s.edge _ _ ne.symm one) (s.top _)
    (s.no _ _ no) (s.bot _) _ (.inr rfl)
  exact n (.inr (h x ⟨hx,xl⟩))

lemma Survey.meets {i j : A} (ne : i ≠ j) (one : s.e i j) :
    ((s.q j).S ∩ s.L i).Nonempty := by
  obtain ⟨x,hx,xl,_⟩ := s.ok j (s.edge _ _ ne.symm one) (s.top _) (s.bot _) (s.bot _) _ (.inr rfl)
  exact ⟨x,hx,xl⟩

lemma Survey.stable_inside {i j : A} {D : Set V} (part : IsPart G (s.L i) D)
    {x : V} (hx : x ∈ D) (hs : x ∈ (s.q j).S) : (s.q j).S ∩ s.L i ⊆ D :=
  fun _ hy => part.grow hx hy.2 ((s.q j).stable hs hy.1)

variable [Finite V] [Finite A]

lemma Survey.private_vertex (hom : Hom s I) (w : ∀ i ∈ I, HasWitness s i)
    (non : I.Nonempty) :
    ∃ i ∈ I, ∃ z ∈ (s.q i).S, ∀ j ∈ I, z ∈ (s.q j).S → j = i := by
  let safe := fun (D : Set A) (z : V) => ∀ j ∈ I, z ∈ (s.q j).S → j ∈ D
  let F : Set (Set A) := {D | D.Nonempty ∧ D ⊆ I ∧
    (D = I ∨ ∃ p ∈ I, p ∉ D ∧ ∀ j ∈ D, ∀ z ∈ (s.q j).S ∩ s.L p, safe D z)}
  have ni : F.Nonempty := ⟨I,non,Set.Subset.rfl,.inl rfl⟩
  obtain ⟨D,⟨⟨i,id'⟩,sub,inv⟩,mini⟩ := F.toFinite.exists_minimalFor id F ni
  have ii := sub id'
  have ex : ∃ C, IsPart G (s.L i) C ∧ ∀ z, (∀ x ∈ C, G.Adj z x) →
      ∀ j ∈ D, z ∈ (s.q j).S → safe D z := by
    rcases inv with eq|⟨p,pi,pd,prior⟩
    · obtain ⟨x,hx,_⟩ := s.ok i (s.top _) (s.top _) (s.bot _) (s.bot _) _ (.inl rfl)
      obtain ⟨C,c,_⟩ := hasPart G (s.kin i hx)
      exact ⟨C,c,fun _ _ _ _ _ j hj _ => eq.symm ▸ hj⟩
    · have ne : i ≠ p := by rintro rfl; contradiction
      have e := hom i ii p pi ne
      obtain ⟨x,xp,xl⟩ := s.meets ne e
      obtain ⟨C,c,xc⟩ := hasPart G xl
      refine ⟨C,c,?_⟩
      intro z sees j jd zj
      exact prior j jd z ⟨zj,s.transfer ne e
        (fun a ha => sees a (s.stable_inside c xc xp ha))⟩
  obtain ⟨C,c,old⟩ := ex
  obtain ⟨z,zi,see⟩ := w _ ii C c
  refine ⟨i,ii,z,zi,?_⟩
  intro j ji zj
  by_contra ne
  have jd := old z see i id' zi j ji zj
  have ed := hom i ii j ji (Ne.symm ne)
  obtain ⟨u,uj,ul⟩ := s.meets (Ne.symm ne) ed
  obtain ⟨C',c',uc⟩ := hasPart G ul
  have diff : C' ≠ C := by
    rintro rfl
    exact (s.q j).stable zj uj (see u uc)
  let D' := {k ∈ D | ∃ y ∈ C', y ∈ (s.q k).S}
  have down : D' ⊆ D := fun _ h => h.1
  have out : i ∉ D' := by
    rintro ⟨_,x,hx,xi⟩
    exact s.sout i x xi (c'.sub hx)
  have next : D' ∈ F := by
    refine ⟨⟨j,jd,u,uc,uj⟩,down.trans sub,.inr ⟨i,ii,out,?_⟩⟩
    rintro k ⟨kd,x,xc,xk⟩ y hy l li yl
    have yc := s.stable_inside c' xc xk hy
    exact ⟨old y (fun a ha => c'.join c diff yc ha) k kd hy.1 l li yl,y,yc,yl⟩
  have back : D ⊆ D' := mini next down
  exact out (back id')

lemma Survey.private_bound (hom : Hom s I) (w : ∀ i ∈ I, HasWitness s i) :
    I.ncard ≤ Nat.card V := by
  let all (D : Set A) := ⋃ i ∈ D, (s.q i).S
  have bd (D : Set A) (di : D ⊆ I) : D.ncard ≤ (all D).ncard := by
    generalize size : D.ncard = n
    induction n using Nat.strong_induction_on generalizing D with
    | h n ih =>
      subst n
      rcases D.eq_empty_or_nonempty with hd|non
      · simp [hd]
      obtain ⟨i,id',z,zi,priv⟩ := s.private_vertex
        (I := D) (fun i hi j hj => hom i (di hi) j (di hj)) (fun i hi => w i (di hi)) non
      have lt : D \ {i} ⊂ D := Set.ssubset_iff_of_subset Set.sdiff_subset |>.mpr
        ⟨i,id',fun h => h.2 rfl⟩
      have small := ih _ (Set.ncard_lt_ncard lt) _ (Set.sdiff_subset.trans di) rfl
      rw [Set.ncard_sdiff_singleton_of_mem id'] at small
      have diff : all (D \ {i}) ⊂ all D := by
        constructor
        · exact Set.biUnion_subset_biUnion_left Set.sdiff_subset
        · intro rev
          obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp (rev (Set.mem_biUnion id' zi))
          exact hj.2 (priv j hj.1 hz)
      have := Set.ncard_lt_ncard diff
      omega
  exact (bd I Set.Subset.rfl).trans (Set.ncard_le_card _)
end Lemmata.PerfectComm.Separator
