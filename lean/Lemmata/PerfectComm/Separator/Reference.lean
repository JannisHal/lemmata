module

public import Lemmata.PerfectComm.Separator.Lift

/-! A reference for every edge whose ends some new vertex misses. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V A : Type} {G : SimpleGraph V} {s : Survey G A} {B H : Set A}
  {F : SimpleGraph (V ⊕ B)}

def edges (G : SimpleGraph V) := {e : V × V | G.Adj e.1 e.2}

lemma edge_sum [Finite V] (G : SimpleGraph V) :
    (edges G).ncard + (edges Gᶜ).ncard ≤ (Nat.card V)^2 := by
  have d : Disjoint (edges G) (edges Gᶜ) := Set.disjoint_left.mpr fun _ h e => e.2 h
  rw [← Set.ncard_union_eq d]
  exact (Set.ncard_le_card _).trans_eq (by rw [Nat.card_prod,pow_two])

structure Ref (s : Survey G A) (H J : Set A) : Prop where
  sub : J ⊆ H
  get : ∀ i ∈ H, ∀ x u, G.Adj x u → x ∉ s.L i → u ∉ s.L i → ∃ j ∈ J, x ∉ s.L j ∧ u ∉ s.L j

lemma references [Finite V] [Finite A] (s : Survey G A) (H : Set A) :
    ∃ J, Ref s H J ∧ 2*J.ncard ≤ (edges G).ncard := by
  let X := {J | Ref s H J}
  have nh : H ∈ X := ⟨Set.Subset.rfl,fun i hi _ _ _ a b => ⟨i,hi,a,b⟩⟩
  obtain ⟨J,hj,minimal⟩ := X.toFinite.exists_minimalFor id X ⟨H,nh⟩
  change Ref s H J at hj
  have get (j : J) : ∃ t ∈ edges G, t.1 ∉ s.L j ∧ t.2 ∉ s.L j ∧
      ∀ k ∈ J, t.1 ∉ s.L k → t.2 ∉ s.L k → k = j.val := by
    by_contra! h
    have h' : J \ {j.val} ∈ X := by
      refine ⟨Set.sdiff_subset.trans hj.sub,?_⟩
      intro i hi x u adj a b
      obtain ⟨k,hk,hx,hu⟩ := hj.get i hi x u adj a b
      by_cases eq : k = j.val
      · subst k
        obtain ⟨l,hl,lx,lu,ne⟩ := h (x,u) adj hx hu
        exact ⟨l,⟨hl,ne⟩,lx,lu⟩
      exact ⟨k,⟨hk,eq⟩,hx,hu⟩
    exact (minimal h' Set.sdiff_subset j.property).2 rfl
  choose a adj miss miss' uniq using get
  let b := fun i : J => (a i).swap
  have eq (i j : J) (e : a i = a j) : i = j := by
    apply Subtype.ext
    apply uniq j i i.property <;> rw [← e]
    · exact miss i
    · exact miss' i
  have dis : Disjoint (Set.range a) (Set.range b) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,e⟩
    have ji : j = i := by
      apply Subtype.ext
      apply uniq i j j.property <;> rw [← e]
      · exact miss' j
      · exact miss j
    subst j
    exact (show G.Adj (a i).1 (a i).2 from adj i).ne (congrArg Prod.snd e)
  have sub : Set.range a ∪ Set.range b ⊆ edges G := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact adj i
    · exact G.adj_symm (adj i)
  have bd := Set.ncard_le_ncard sub
  have inj : Function.Injective a := fun i j h => eq i j h
  have inj' : Function.Injective b := Prod.swap_injective.comp inj
  rw [Set.ncard_union_eq dis,Set.ncard_range_of_injective inj,Set.ncard_range_of_injective inj',
    Nat.card_coe_set_eq,← two_mul] at bd
  exact ⟨J,hj,bd⟩

def zone (G : SimpleGraph V) (L : Set (Set V)) (u v : V) :=
  {x | G.Adj u x ∧ G.Adj v x ∧ ∀ l ∈ L, x ∉ l → u ∈ l ∨ v ∈ l}

lemma Fits.inside (f : Fits s B F) (five : NoFive F) (hb : H ⊆ B) (hom : Hom s H)
    {J : Set A} (ref : Ref s H J) {i : A} (hi : i ∈ H) {u v : V}
    (hu : u ∈ (s.q i).S) (hv : v ∈ (s.q i).S) : zone G (s.L '' J) u v ⊆ s.L i := by
  intro x hx
  by_contra no
  have ou := s.sout i u hu
  have ov := s.sout i v hv
  obtain ⟨j,hj,jx,ju⟩ := ref.get i hi x u hx.1.symm no ou
  obtain ⟨k,hk,kx,kv⟩ := ref.get i hi x v hx.2.1.symm no ov
  have jv := (hx.2.2 _ ⟨j,hj,rfl⟩ jx).resolve_left ju
  have ku := (hx.2.2 _ ⟨k,hk,rfl⟩ kx).resolve_right kv
  have ne : k ≠ j := by rintro rfl; contradiction
  let a : B := ⟨k,hb (ref.sub hk)⟩
  let b : B := ⟨j,hb (ref.sub hj)⟩
  apply five (.inl x) (p:=.inr a) (p':=.inr b) (x:=.inl u) (y:=.inl v)
  · exact fun h => kx ((f.vis _ _).mp h)
  · exact fun h => jx ((f.vis _ _).mp h)
  · exact (f.old _ _).mpr hx.1.symm
  · exact (f.old _ _).mpr hx.2.1.symm
  · exact (f.pair a b (fun e => ne (congrArg Subtype.val e))).mpr (hom k (ref.sub hk) j (ref.sub hj) ne)
  · exact fun h => (s.q i).stable hu hv ((f.old _ _).mp h)
  · exact ((f.vis u a).mpr ku).symm
  · exact fun h => ju ((f.vis _ _).mp h.symm)
  · exact fun h => kv ((f.vis _ _).mp h.symm)
  · exact ((f.vis v b).mpr jv).symm

lemma Fits.lam (f : Fits s B F) (par : Parity F) (hb : H ⊆ B) (hom : Hom s H)
    {W T : Set V} (ac : AntiConn G W) (st : Stable G T) (tw : T ⊆ Common G W) :
    Lam T {i ∈ H | ¬W ⊆ s.L i} (fun i x => x ∈ s.L i) := by
  let a : V → V ⊕ B := Sum.inl
  let P : Set (V ⊕ B) := {y | ∃ i : B, i.val ∈ H ∧ ¬W ⊆ s.L i ∧ y = .inr i}
  have aa : AntiConn F (a '' W) := by
    refine ⟨ac.1.image _,?_⟩
    intro D sub dn ne
    have sm : a ⁻¹' D ⊆ W := fun x hx => by
      obtain ⟨y,hy,e⟩ := sub hx
      exact (show y = x from Sum.inl.inj e) ▸ hy
    obtain ⟨z,hz⟩ := dn
    obtain ⟨x,_,rfl⟩ := sub hz
    have nd : a ⁻¹' D ≠ W := fun e => ne (Set.Subset.antisymm sub (Set.image_subset_iff.mpr e.ge))
    obtain ⟨u,hu,v,hv,nv,no⟩ := ac.2 _ sm ⟨x,hz⟩ nd
    exact ⟨a u,hu,a v,⟨v,hv,rfl⟩,nv,fun e => no ((f.old _ _).mp e)⟩
  have lam : Lam (a '' T) P F.Adj := by
    refine par aa ?_ ?_ ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (f.old _ _).mpr (tw hx y hy)
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e; exact st hx hy ((f.old _ _).mp e)
    · rintro _ ⟨i,_,no,rfl⟩ h
      exact no (fun x hx => (f.vis _ _).mp (h (a x) ⟨x,hx,rfl⟩))
    · rintro _ ⟨i,hi,_,rfl⟩ _ ⟨j,hj,_,rfl⟩ diff
      have ne : i ≠ j := fun e => diff (congrArg Sum.inr e)
      exact (f.pair _ _ ne).mpr (hom _ hi _ hj (fun e => ne (Subtype.ext e)))
  intro i hi j hj x hx y hy z hz ix jx iy jy iz jz
  let u : B := ⟨i,hb hi.1⟩
  let v : B := ⟨j,hb hj.1⟩
  have ofL (w : B) (t : V) : F.Adj (.inr w) (a t) ↔ t ∈ s.L w :=
    (F.adj_comm _ _).trans (f.vis _ _)
  exact lam (i:=.inr u) ⟨u,hi.1,hi.2,rfl⟩ (j:=.inr v) ⟨v,hj.1,hj.2,rfl⟩
    (x:=a x) ⟨x,hx,rfl⟩ (y:=a y) ⟨y,hy,rfl⟩ (z:=a z) ⟨z,hz,rfl⟩
    ((ofL u x).mpr ix) (mt (ofL v x).mp jx) (mt (ofL u y).mp iy)
    ((ofL v y).mpr jy) (mt (ofL u z).mp iz) (mt (ofL v z).mp jz)

end Lemmata.PerfectComm.Separator
