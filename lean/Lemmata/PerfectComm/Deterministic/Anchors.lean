module

public import Lemmata.PerfectComm.Deterministic.Time.Words
public import Lemmata.PerfectComm.Iterated.Bins

@[expose] public section

/-! A deterministic exceptional set for stable anchors. One cyclic
orientation of each ordered triple suffices for the sharp mass estimate.
Two maximal searches for a triangle on private witnesses suffice. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated Finset Classical

variable {α β : Type} {G : SimpleGraph α} {A D K S T U : Finset α}
  {a b c x y z : α} {w : α → ℝ} {p : ℝ}

theorem mass_union (nn : NN w) (I : Finset β) (f : β → Finset α) :
    Weighted.mass w (I.biUnion f) ≤ ∑ i ∈ I, Weighted.mass w (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [Weighted.mass]
  | @insert j I hj ih =>
    rw [biUnion_insert, sum_insert hj]
    exact (nn.join _ _).trans (add_le_add le_rfl ih)

theorem mass_union_le (nn : NN w) {I : Finset β} {f : β → Finset α}
    (h : ∀ i ∈ I, Weighted.mass w (f i) ≤ p) :
    Weighted.mass w (I.biUnion f) ≤ I.card * p := by
  apply (mass_union nn I f).trans
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

theorem mass_shadow (nn : NN w) (h : ∀ v ∈ D, deg G w A v ≤ p) :
    Weighted.mass w (shadow G A D) ≤ D.card * p := by
  have eq : shadow G A D = D.biUnion (nbr G A) := by
    ext x
    simp only [mem_shadow,mem_biUnion,mem_nbr]
    aesop
  rw [eq]
  exact mass_union_le nn h

theorem shadow_mono {B E : Finset α} (g : SimpleGraph α) (h : A ⊆ B) (k : D ⊆ E) :
    shadow g A D ⊆ shadow g B E := by
  intro v hv
  obtain ⟨va,x,xd,xv⟩ := mem_shadow.mp hv
  exact mem_shadow.mpr ⟨h va,x,k xd,xv⟩

theorem shadow_join (g : SimpleGraph α) (B I J : Finset α) :
    shadow g B (I ∪ J) = shadow g B I ∪ shadow g B J := by
  ext x
  simp only [mem_shadow,mem_union]
  aesop

/-- Public labels are encoded injectively. All tie breaking uses the
lexicographic order on the same codes used for the finite tables. -/
abbrev Labels := Time.Codec

@[instance_reducible] def Labels.order [Labels α] : LinearOrder α :=
  LinearOrder.lift' Time.enc Time.Codec.inj

def least [Labels α] (L : Finset α) (h : L.Nonempty) : α :=
  letI : LinearOrder α := Labels.order
  L.min' h

theorem least_mem [Labels α] (L : Finset α) (h : L.Nonempty) : least L h ∈ L := by
  let _ : LinearOrder α := Labels.order
  exact L.min'_mem h

namespace Anchors

/-- Each triangle vertex sees just the corresponding anchor. -/
def Tri (G : SimpleGraph α) (a b c x y z : α) : Prop :=
  (G.Adj a x ∧ Gᶜ.Adj b x ∧ Gᶜ.Adj c x) ∧
  (G.Adj b y ∧ Gᶜ.Adj a y ∧ Gᶜ.Adj c y) ∧
  (G.Adj c z ∧ Gᶜ.Adj a z ∧ Gᶜ.Adj b z) ∧
  G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

def Triangle (G : SimpleGraph α) (a b c : α) (T : Finset α) : Prop :=
  ∃ x y z, Tri G a b c x y z ∧ T = {x,y,z}

theorem to_nine (h : No9 G) (ab : Gᶜ.Adj a b) (ac : Gᶜ.Adj a c) (bc : Gᶜ.Adj b c)
    (s : Triangle G a b c S) (t : Triangle G a b c T) (u : Triangle G a b c U)
    (st : Anti G S T) (su : Anti G S U) (tu : Anti G T U) : False := by
  obtain ⟨x,y,z,⟨⟨ax,bx,cx⟩,⟨by',ay,cy⟩,_,xy,_,_⟩,rfl⟩ := s
  obtain ⟨l,m,n,⟨_,⟨bm,am,cm⟩,⟨cn,an,bn⟩,_,mn,_⟩,rfl⟩ := t
  obtain ⟨r,s,t,⟨⟨ar,br,cr⟩,_,⟨ct,at',bt⟩,_,_,tr⟩,rfl⟩ := u
  have xT := st x (by simp)
  have yT := st y (by simp)
  have xU := su x (by simp)
  have yU := su y (by simp)
  have mU := tu m (by simp)
  have nU := tu n (by simp)
  exact h a x y b m n c t r ax xy by'.symm bm mn cn.symm ct tr ar.symm
    ay bx.symm (yT m (by simp)) bn cm.symm (nU t (by simp)) cr at'.symm
    (xU r (by simp)).symm ab (xT m (by simp)) (yT n (by simp)) bc (mU t (by simp))
    (nU r (by simp)) ac.symm (xU t (by simp)).symm (yU r (by simp)).symm
    am (xT n (by simp)) cy.symm bt (mU r (by simp)) an.symm cx
    (yU t (by simp)).symm br.symm

theorem Triangle.small (s : Triangle G a b c S) : S.card ≤ 3 := by
  obtain ⟨x,y,z,_,rfl⟩ := s
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
    (by simp)) 1)

theorem Triangle.sees (s : Triangle G a b c S) (hx : x ∈ S) : ∃ v ∈ S, G.Adj v x := by
  obtain ⟨i,j,k,⟨_,_,_,ij,jk,ki⟩,rfl⟩ := s
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨k,by simp,ki⟩
  · exact ⟨i,by simp,ij⟩
  · exact ⟨j,by simp,jk⟩

theorem Triangle.anti (s : Triangle G a b c S) (h : T ⊆ A \ shadow G A S) :
    Anti G S T := by
  intro i hi j hj
  obtain ⟨ja,jn⟩ := mem_sdiff.mp (h hj)
  refine (G.compl_adj _ _).mpr ⟨?_,fun ij => jn (mem_shadow.mpr ⟨ja,i,hi,ij⟩)⟩
  rintro rfl
  exact jn (mem_shadow.mpr ⟨ja,s.sees hi⟩)

variable [Labels α]

/-- Lexicographic order is on vertices, never on a powerset. -/
def triangles (G : SimpleGraph α) (A : Finset α) (a b c : α) :
    Finset (Lex (α × Lex (α × α))) :=
  ((A ×ˢ A ×ˢ A).filter (fun t => Tri G a b c t.1 t.2.1 t.2.2)).image
    (fun t => toLex (t.1,toLex t.2))

def find (G : SimpleGraph α) (A : Finset α) (a b c : α) : Finset α :=
  let L := triangles G A a b c
  if h : L.Nonempty then
    let t := ofLex (least L h)
    {t.1, (ofLex t.2).1, (ofLex t.2).2}
  else ∅

theorem find_spec (g : SimpleGraph α) (B : Finset α) (i j k : α) :
    find g B i j k ⊆ B ∧ (Triangle g i j k (find g B i j k) ∨ find g B i j k = ∅) ∧
    ((∃ T ⊆ B, Triangle g i j k T) → Triangle g i j k (find g B i j k)) := by
  unfold find
  dsimp only
  split
  next h =>
    obtain ⟨⟨x,y,z⟩,mem,eq⟩ := mem_image.mp (least_mem (triangles g B i j k) h)
    simp only [mem_filter,mem_product] at mem
    rw [← eq]
    simp only [ofLex_toLex]
    refine ⟨?_,Or.inl ⟨x,y,z,mem.2,rfl⟩,fun _ => ⟨x,y,z,mem.2,rfl⟩⟩
    simpa only [insert_subset_iff,singleton_subset_iff] using mem.1
  next h =>
    refine ⟨empty_subset _,.inr rfl,?_⟩
    rintro ⟨T,ts,x,y,z,xyz,rfl⟩
    apply False.elim
    apply h
    refine ⟨_, mem_image.mpr ⟨(x,y,z),mem_filter.mpr ⟨?_,xyz⟩,rfl⟩⟩
    exact mem_product.mpr ⟨ts (by simp),mem_product.mpr ⟨ts (by simp),ts (by simp)⟩⟩

def cut (G : SimpleGraph α) (A : Finset α) (a b c : α) : Finset α :=
  let X := shadow G A (find G A a b c)
  X ∪ shadow G A (find G (A \ X) a b c)

theorem cut_mass (nn : NN w) (sp : Sparse G w A p) (hp : 0 ≤ p) (a b c : α) :
    Weighted.mass w (cut G A a b c) ≤ 6*p := by
  have one (B : Finset α) (ba : B ⊆ A) : Weighted.mass w (shadow G A (find G B a b c)) ≤ 3*p := by
    obtain ⟨sub,ok,_⟩ := find_spec G B a b c
    have sz : (find G B a b c).card ≤ 3 := ok.elim Triangle.small (fun h => by simp [h])
    exact (mass_shadow nn (fun i hi => sp i (ba (sub hi)))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) hp)
  unfold cut
  dsimp only
  apply (nn.join ..).trans
  exact (add_le_add (one _ le_rfl) (one _ sdiff_subset)).trans_eq (by ring)

theorem cut_hits (h : No9 G) (ab : Gᶜ.Adj a b) (ac : Gᶜ.Adj a c) (bc : Gᶜ.Adj b c)
    (u : Triangle G a b c U) (sub : U ⊆ A \ cut G A a b c) : False := by
  let S := find G A a b c
  let B := A \ shadow G A S
  let T := find G B a b c
  have ub : U ⊆ B := fun _ hu => mem_sdiff.mpr ⟨(mem_sdiff.mp (sub hu)).1,
    fun hit => (mem_sdiff.mp (sub hu)).2 (mem_union.mpr (.inl hit))⟩
  have ut : U ⊆ A \ shadow G A T := fun _ hu => mem_sdiff.mpr ⟨(mem_sdiff.mp (sub hu)).1,
    fun hit => (mem_sdiff.mp (sub hu)).2 (mem_union.mpr (.inr hit))⟩
  have s : Triangle G a b c S := (find_spec G A a b c).2.2 ⟨U,ub.trans sdiff_subset,u⟩
  have t : Triangle G a b c T := (find_spec G B a b c).2.2 ⟨U,ub,u⟩
  exact to_nine h ab ac bc s t u (s.anti (find_spec ..).1) (s.anti ub) (t.anti ut)


/-- Use only triples with the least label first. -/
def triples (D : Finset α) :=
  (D ×ˢ D ×ˢ D).filter (fun t =>
    Time.enc t.1 < Time.enc t.2.1 ∧ Time.enc t.1 < Time.enc t.2.2)

lemma triples_size (D : Finset α) : 3 * (triples D).card ≤ D.card ^ 3 := by
  let rot (t : α × α × α) := (t.2.1,t.2.2,t.1)
  have cycle (t) : rot (rot (rot t)) = t := rfl
  have inj : Function.Injective rot :=
    Function.LeftInverse.injective (f:=rot) (g:=rot ∘ rot) cycle
  let X := triples D
  let Y := X.image rot
  let Z := Y.image rot
  have xy : Disjoint X Y := by
    apply disjoint_left.mpr
    intro t ht hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    exact lt_asymm (mem_filter.mp hs).2.1 (mem_filter.mp ht).2.2
  have xz : Disjoint X Z := by
    apply disjoint_left.mpr
    intro t ht hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    exact lt_asymm (mem_filter.mp hw).2.2 (mem_filter.mp ht).2.1
  have yz : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro t ht hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨w,hw,eq⟩ := mem_image.mp hz
    exact disjoint_left.mp xy hs (inj eq ▸ hw)
  let P := D ×ˢ D ×ˢ D
  have closed {B} (sub : B ⊆ P) : B.image rot ⊆ P := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨u,vw⟩ := mem_product.mp (sub hs)
    obtain ⟨v,w⟩ := mem_product.mp vw
    exact mem_product.mpr ⟨v,mem_product.mpr ⟨w,u⟩⟩
  have xp : X ⊆ P := filter_subset ..
  have le := card_le_card (union_subset xp (union_subset (closed xp) (closed (closed xp))))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨xy,xz⟩),
    card_union_of_disjoint yz,card_image_of_injective _ inj,card_image_of_injective _ inj,
    card_image_of_injective _ inj,card_product,card_product] at le
  change 3 * X.card ≤ _
  linarith

lemma three_labels {B : Finset α} (big : 2 < B.card) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Time.enc a < Time.enc b ∧ Time.enc a < Time.enc c := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp big
  rcases lt_or_gt_of_ne (Time.Codec.inj.ne ab) with h | h
  · rcases lt_or_gt_of_ne (Time.Codec.inj.ne ac) with g | g
    · exact ⟨a,ha,b,hb,c,hc,ab,ac,bc,h,g⟩
    · exact ⟨c,hc,a,ha,b,hb,ac.symm,bc.symm,ab,g,g.trans h⟩
  · rcases lt_or_gt_of_ne (Time.Codec.inj.ne bc) with g | g
    · exact ⟨b,hb,a,ha,c,hc,ab.symm,bc,ac,h,g⟩
    · exact ⟨c,hc,a,ha,b,hb,ac.symm,bc.symm,ab,g.trans h,g⟩

def error (G : SimpleGraph α) (A D : Finset α) :=
  (triples D).biUnion fun t => cut G A t.1 t.2.1 t.2.2

theorem error_sharp (nn : NN w) (sp : Sparse G w A p) (hp : 0 ≤ p) (D : Finset α) :
    Weighted.mass w (error G A D) ≤ (D.card : ℝ)^3 * (2*p) := by
  apply (mass_union_le (I := triples D) (f := fun t => cut G A t.1 t.2.1 t.2.2)
    nn (fun t _ => cut_mass nn sp hp ..)).trans
  have sz : 3 * ((triples D).card : ℝ) ≤ (D.card:ℝ)^3 := by exact_mod_cast triples_size D
  linarith only [mul_le_mul_of_nonneg_right sz hp]

theorem error_mass (nn : NN w) (sp : Sparse G w A p) (hp : 0 ≤ p) (D : Finset α) :
    Weighted.mass w (error G A D) ≤ (D.card : ℝ)^3 * (6*p) :=
  (error_sharp nn sp hp D).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- All vertices to be excluded unless covered by the two reported names. -/
def target (G : SimpleGraph α) (A D : Finset α) :=
  shadow G A D \ error G A D

omit [Labels α] in
theorem private_witness (cover : U ⊆ shadow G A D) :
    ∃ B ⊆ D, U ⊆ shadow G A B ∧
       ∀ a ∈ B, ∃ v ∈ U, G.Adj a v ∧ ∀ b ∈ B, a ≠ b → ¬G.Adj b v := by
  let L := D.powerset.filter fun B => U ⊆ shadow G A B
  obtain ⟨B,hB,lo⟩ := L.exists_min_image card ⟨D,mem_filter.mpr ⟨mem_powerset.mpr le_rfl,cover⟩⟩
  obtain ⟨bd,h⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp bd,h,?_⟩
  intro a ha
  have no : ¬U ⊆ shadow G A (B.erase a) :=
    fun e => (card_erase_lt_of_mem ha).not_ge (lo _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp bd)),e⟩))
  obtain ⟨v,vu,miss⟩ := not_subset.mp no
  obtain ⟨va,b,hb,bv⟩ := mem_shadow.mp (h vu)
  have ex (c) (cb : c ∈ B) (ac : a ≠ c) (cv : G.Adj c v) : False :=
    miss (mem_shadow.mpr ⟨va,c,mem_erase.mpr ⟨ac.symm,cb⟩,cv⟩)
  have eq : a = b := by_contra (fun ne => ex _ hb ne bv)
  exact ⟨v,vu,eq.symm ▸ bv,ex⟩

/-- Only the proof of coverage takes a minimum over a powerset. The
algorithm enumerates the empty set, singletons and pairs. -/
theorem cover (h : No9 G) (stable : Gᶜ.IsClique (D : Set α)) (cl : G.IsClique (K : Set α))
    (A : Finset α) : ∃ B ⊆ D, B.card ≤ 2 ∧ K ∩ target G A D ⊆ shadow G A B := by
  let U := K ∩ target G A D
  have seen : U ⊆ shadow G A D := inter_subset_right.trans sdiff_subset
  have avoid {x} (hx : x ∈ U) {b} (hb : b ∈ D) (no : ¬G.Adj b x) : Gᶜ.Adj b x := by
    obtain ⟨_,i,hi,ix⟩ := mem_shadow.mp (seen hx)
    exact (G.compl_adj ..).mpr ⟨fun eq => other (stable hi (eq ▸ hb) ix.ne) ix,no⟩
  obtain ⟨B,bd,hit,priv⟩ := private_witness seen
  refine ⟨B,bd,?_,hit⟩
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,lab⟩ := three_labels big
  obtain ⟨x,hx,ax,px⟩ := priv a ha
  obtain ⟨y,hy,by',py⟩ := priv b hb
  obtain ⟨z,hz,cz,pz⟩ := priv c hc
  have tri : Tri G a b c x y z := by
    refine ⟨⟨ax,avoid hx (bd hb) (px b hb ab),avoid hx (bd hc) (px c hc ac)⟩,
      ⟨by',avoid hy (bd ha) (py a ha ab.symm),avoid hy (bd hc) (py c hc bc)⟩,
      ⟨cz,avoid hz (bd ha) (pz a ha ac.symm),avoid hz (bd hb) (pz b hb bc.symm)⟩,
      cl (mem_inter.mp hx).1 (mem_inter.mp hy).1 ?_,
      cl (mem_inter.mp hy).1 (mem_inter.mp hz).1 ?_,
      cl (mem_inter.mp hz).1 (mem_inter.mp hx).1 ?_⟩
    · exact fun eq => px b hb ab (eq.symm ▸ by')
    · exact fun eq => py c hc bc (eq.symm ▸ cz)
    · exact fun eq => pz a ha ac.symm (eq.symm ▸ ax)
  apply cut_hits (A := A) h (stable (bd ha) (bd hb) ab) (stable (bd ha) (bd hc) ac)
    (stable (bd hb) (bd hc) bc) (U := {x,y,z}) ⟨x,y,z,tri,rfl⟩
  have sub : U ⊆ A \ cut G A a b c := by
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_shadow.mp (seen hv)).1,
      fun bad => (mem_sdiff.mp (mem_inter.mp hv).2).2
        (mem_biUnion.mpr ⟨(a,b,c),mem_filter.mpr
          ⟨mem_product.mpr ⟨bd ha,mem_product.mpr ⟨bd hb,bd hc⟩⟩,lab⟩,bad⟩)⟩
  exact insert_subset (sub hx) (insert_subset (sub hy) (singleton_subset_iff.mpr (sub hz)))

end Anchors

/-- Enumerate at most k names from D, with explicit padding. -/
def choices (D : Finset α) : ℕ → Finset (Finset α)
  | 0 => {∅}
  | k+1 => let I := choices D k
           I ∪ (D ×ˢ I).image (fun t => insert t.1 t.2)

theorem choices_size (D : Finset α) (k : ℕ) :
    (choices D k).card ≤ (D.card + 1)^k := by
  induction k with
  | zero => simp [choices]
  | succ k ih =>
    rw [choices,pow_succ',add_mul,one_mul,add_comm]
    apply (card_union_le ..).trans
    apply Nat.add_le_add (by exact ih)
    exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_left _ ih)

@[simp] theorem mem_choices {k : ℕ} : S ∈ choices D k ↔ S ⊆ D ∧ S.card ≤ k := by
  induction k generalizing S with
  | zero => simp [choices, and_comm]; rintro rfl; exact empty_subset _
  | succ k ih =>
    rw [choices]
    constructor
    · intro h
      rcases mem_union.mp h with old | more
      · exact ⟨(ih.mp old).1,Nat.le_succ_of_le (ih.mp old).2⟩
      obtain ⟨⟨v,T⟩,mem,rfl⟩ := mem_image.mp more
      obtain ⟨vd,ht⟩ := mem_product.mp mem
      exact ⟨insert_subset vd (ih.mp ht).1,
        (card_insert_le ..).trans (Nat.add_le_add_right (ih.mp ht).2 1)⟩
    · rintro ⟨sd,sz⟩
      by_cases small : S.card ≤ k
      · exact mem_union.mpr (.inl (ih.mpr ⟨sd,small⟩))
      obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
      exact mem_union.mpr (.inr (mem_image.mpr ⟨(v,S.erase v),
        mem_product.mpr ⟨sd hv,ih.mpr ⟨(erase_subset ..).trans sd,by
          rw [card_erase_of_mem hv]; omega⟩⟩,insert_erase hv⟩))

end Lemmata.PerfectComm.StabGen
