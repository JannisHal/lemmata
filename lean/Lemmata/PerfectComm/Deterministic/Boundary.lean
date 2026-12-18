module

public import Lemmata.PerfectComm.Deterministic.Menu

@[expose] public section

/-! The boundary construction from PerfectComm.Iterated.Boundary with
label order, explicit bins and the actual generated menu. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Border
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} [Fintype α] [Labels α] {G : SimpleGraph α} {w : α → ℝ} {q : ℝ} {m : ℕ}
  {V A D U : Finset α} {a b x : α}

def idx (x : α) : ℕ :=
  letI : LinearOrder α := Labels.order
  (univ.filter fun y => y < x).card

private theorem idx_inj : Function.Injective (idx (α:=α)) := by
  let _ : LinearOrder α := Labels.order
  have sm : StrictMono (idx (α:=α)) := by
    intro x y xy
    apply card_lt_card
    refine ⟨?_,?_⟩
    · exact fun z hz => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hz).2 xy⟩
    · intro sub
      have h := mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,xy⟩))
      exact lt_irrefl _ h.2
  exact sm.injective

def pick (G : SimpleGraph α) (A : Finset α) (x : α) : α :=
  minimize (nbr G A x) idx x

private lemma picked (f : Boundary G D A U) (hx : x ∈ U) :
    pick G A x ∈ A ∧ G.Adj (pick G A x) x ∧
      ∀ c ∈ A, G.Adj c x → idx (pick G A x) ≤ idx c := by
  have ne : (nbr G A x).Nonempty := by
    obtain ⟨c,hc,cx⟩ := f.cover x hx
    exact ⟨c,mem_nbr.mpr ⟨hc,cx.symm⟩⟩
  obtain ⟨p,mini⟩ := minimize_spec idx x ne
  obtain ⟨pa,xp⟩ := mem_nbr.mp p
  exact ⟨pa,xp.symm,fun c hc cx => mini c (mem_nbr.mpr ⟨hc,cx.symm⟩)⟩

def first (G : SimpleGraph α) (A U : Finset α) (a : α) :=
  U.filter (fun x => pick G A x = a)

def second (G : SimpleGraph α) (A U : Finset α) (a b : α) :=
  U.filter (fun y => pick G A y = b ∧ ¬G.Adj a y)

def earlier (G : SimpleGraph α) (A U : Finset α) (a b : α) :=
  U.filter (fun z => idx (pick G A z) < idx b ∧ ¬G.Adj a z ∧ ¬G.Adj b z)

private lemma make_sides (f : Boundary G D A U) (aa : a ∈ A) (ba : b ∈ A)
    (le : idx b < idx a) :
    Sides G D A U a b (first G A U a) (second G A U a b) (earlier G A U a b) := by
  refine ⟨f,aa,ba,filter_subset ..,filter_subset ..,filter_subset ..,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨xu,eq⟩ := mem_filter.mp hx
    have h := (picked f xu).2
    rw [eq] at h
    exact ⟨h.1,f.other ba xu (fun e => le.not_ge (h.2 b ba e))⟩
  · intro y hy
    obtain ⟨yu,eq,miss⟩ := mem_filter.mp hy
    exact ⟨eq ▸ (picked f yu).2.1,f.other aa yu miss⟩
  · intro z hz
    obtain ⟨zu,_,ma,mb⟩ := mem_filter.mp hz
    exact ⟨f.other aa zu ma,f.other ba zu mb⟩
  · intro z hz
    obtain ⟨zu,small,_⟩ := mem_filter.mp hz
    obtain ⟨ca,cz,_⟩ := picked f zu
    refine ⟨pick G A z,ca,cz,?_,?_⟩
    · intro x hx
      obtain ⟨xu,eq⟩ := mem_filter.mp hx
      exact f.other ca xu (fun e => (small.trans le).not_ge
        (by rw [← eq]; exact (picked f xu).2.2 _ ca e))
    · intro y hy
      obtain ⟨yu,eq,_⟩ := mem_filter.mp hy
      exact f.other ca yu (fun e => small.not_ge
        (by rw [← eq]; exact (picked f yu).2.2 _ ca e))

private lemma one_or_more (f : Boundary G D A U) (K : Finset α)
    (hk : G.IsClique (K : Set α)) :
    K ∩ U = ∅ ∨ (∃ a ∈ A, K ∩ U ⊆ nbr G U a) ∨
    ∃ a ∈ A, ∃ b ∈ A, idx b < idx a ∧
      ∃ x ∈ first G A U a, ∃ y ∈ second G A U a b, G.Adj x y ∧
        K ∩ U ⊆ nbr G U a ∪ (nbr G U b ∪ Sides.joint G (earlier G A U a b) x y) := by
  by_cases zero : K ∩ U = ∅
  · exact .inl zero
  right
  let score (v : α) := idx (pick G A v)
  obtain ⟨x,hx,mx⟩ := (K ∩ U).exists_max_image score (nonempty_iff_ne_empty.mpr zero)
  obtain ⟨xk,xu⟩ := mem_inter.mp hx
  let a := pick G A x
  have aa : a ∈ A := (picked f xu).1
  have ax : G.Adj a x := (picked f xu).2.1
  let R := (K ∩ U) \ nbr G U a
  by_cases done : R = ∅
  · exact .inl ⟨a,aa,sdiff_eq_empty_iff_subset.mp done⟩
  right
  obtain ⟨y,hy,my⟩ := R.exists_max_image score (nonempty_iff_ne_empty.mpr done)
  obtain ⟨hip,hn⟩ := mem_sdiff.mp hy
  obtain ⟨yk,yu⟩ := mem_inter.mp hip
  let b := pick G A y
  have ba : b ∈ A := (picked f yu).1
  have by' : G.Adj b y := (picked f yu).2.1
  have ay : ¬G.Adj a y := fun e => hn (mem_nbr.mpr ⟨yu,e⟩)
  have ab : idx b < idx a := lt_of_le_of_ne (mx y hip) (fun e =>
    ay (by rw [← idx_inj e]; exact by'))
  have xy : x ≠ y := fun e => ay (e ▸ ax)
  refine ⟨a,aa,b,ba,ab,x,mem_filter.mpr ⟨xu,rfl⟩,y,mem_filter.mpr ⟨yu,rfl,ay⟩,
    hk xk yk xy,?_⟩
  intro z hz
  obtain ⟨zk,zu⟩ := mem_inter.mp hz
  by_cases az : G.Adj a z
  · exact mem_union.mpr (.inl (mem_nbr.mpr ⟨zu,az⟩))
  apply mem_union.mpr
  right
  by_cases bz : G.Adj b z
  · exact mem_union.mpr (.inl (mem_nbr.mpr ⟨zu,bz⟩))
  have zr : z ∈ R := mem_sdiff.mpr ⟨hz,fun h => az (mem_nbr.mp h).2⟩
  have le : idx (pick G A z) < idx b := by
    apply lt_of_le_of_ne (my z zr)
    intro e
    have eq : pick G A z = b := idx_inj e
    exact bz (eq ▸ (picked f zu).2.1)
  exact mem_union.mpr (.inr (Sides.joint_iff.mpr ⟨mem_filter.mpr ⟨zu,le,az,bz⟩,
    hk xk zk (fun e => az (e ▸ ax)),hk yk zk (fun e => bz (e ▸ by'))⟩))

lemma menu_size (r s : ℕ) (hr : 2 ≤ r) (hs : s ≤ r^2) :
    s + s*s*(r+1) + 1 ≤ r^7 := by
  have r1 : 0 < r := by omega
  calc
    _ ≤ r^2 + r^2*r^2*(r+1) + 1 := by gcongr
    _ ≤ 4*r^5 := by
      have h1 := Nat.pow_le_pow_right r1 (by decide : 2 ≤ 5)
      have h2 := Nat.pow_le_pow_right r1 (by decide : 4 ≤ 5)
      have h3 : 1 ≤ r^5 := Nat.one_le_pow _ _ r1
      linarith only [h1,h2,h3]
    _ ≤ r^2*r^5 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring


def level (G : SimpleGraph α) (w : α → ℝ) (q : ℝ) (m : ℕ) (A U : Finset α) :=
  let I := (A ×ˢ A).filter fun e => idx e.2 < idx e.1
  let N := nbr G U
  let B (e : α × α) := (Bins.collect G w q m (first G A U e.1)
    (second G A U e.1 e.2) (earlier G A U e.1 e.2)).image fun T => N e.1 ∪ (N e.2 ∪ T)
  insert ∅ ((A.image N) ∪ I.biUnion B)

/-- A level only needs neighborhoods and sets of small mass. In particular a
large isolated singleton cannot appear among the pieces. -/
def Part (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) (T : Finset α) :=
  T ⊆ V ∧ (Weighted.mass w T ≤ 2*q ∨ ∃ v ∈ V, T ⊆ nbr G V v)

omit [Fintype α] [Labels α] in
lemma part_piece {T} (h : Part G w V q T) : Piece G w V q T := ⟨h.1,Or.inr h.2⟩

omit [Fintype α] [Labels α] in
lemma pack_piece {T} {k : ℕ} (h : Pack (Part G w V q) k T) : Pack (Piece G w V q) k T := by
  obtain ⟨L,sz,ok,eq⟩ := h
  exact ⟨L,sz,fun S hs => part_piece (ok S hs),eq⟩

omit [Fintype α] [Labels α] in
private lemma to_part (f : Boundary G D A U) (uv : U ⊆ V) (av : A ⊆ V) (pq : 0 < q)
    {T} (h : Piece G w U q T) : Part G w V q T := by
  refine ⟨h.1.trans uv,?_⟩
  rcases h.2 with tiny | small | ⟨x,hx,sub⟩
  · rcases T.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · left
      simp only [Weighted.mass,sum_empty]
      positivity
    obtain ⟨a,ha,ax⟩ := f.cover x (h.1 hx)
    refine .inr ⟨a,av ha,?_⟩
    intro y hy
    exact mem_nbr.mpr ⟨uv (h.1 hy),card_le_one.mp tiny x hx y hy ▸ ax⟩
  · exact .inl small
  · exact .inr ⟨x,uv hx,sub.trans (filter_subset_filter _ uv)⟩

def choices (r m : ℕ) := r + r*r*(m+1) + 1

theorem level_count (nn : NN w) (pq : 0 < q)
    (cap : Weighted.mass w V ≤ m*q) (f : Boundary G D A U)
    (uv : U ⊆ V) (av : A ⊆ V) :
    Menu G (fun R => R ⊆ U ∧ Pack (Part G w V q) 3 R) U
      (choices A.card m) (level G w q m A U) := by
  let I := (A ×ˢ A).filter fun e => idx e.2 < idx e.1
  let L (e : α × α) := Bins.collect G w q m (first G A U e.1)
    (second G A U e.1 e.2) (earlier G A U e.1 e.2)
  have get (e : α × α) (he : e ∈ I) :
      (L e).card ≤ m+1 ∧ (∀ T ∈ L e, Piece G w U q T) ∧
        ∀ x ∈ first G A U e.1, ∀ y ∈ second G A U e.1 e.2, G.Adj x y →
          ∃ T ∈ L e, Sides.joint G (earlier G A U e.1 e.2) x y ⊆ T := by
    obtain ⟨prod,le⟩ := mem_filter.mp he
    obtain ⟨aa,ba⟩ := mem_product.mp prod
    exact Bins.collect_ok (make_sides f aa ba le) nn pq ((nn.mono uv).trans cap) le_rfl
  let N := nbr G U
  let B (e : α × α) := (L e).image fun T => N e.1 ∪ (N e.2 ∪ T)
  have bs (e) (he : e ∈ I) : (B e).card ≤ m+1 := card_image_le.trans (get e he).1
  have sub (v) (h : v ∈ A) : Part G w V q (N v) := by
    refine ⟨(nbr_sub ..).trans uv,.inr ⟨v,av h,?_⟩⟩
    exact filter_subset_filter _ uv
  change Menu _ _ _ _ (insert ∅ ((A.image N) ∪ I.biUnion B))
  refine ⟨?_,?_,?_⟩
  · have si : I.card ≤ A.card*A.card :=
      (card_le_card (filter_subset ..)).trans_eq (card_product A A)
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le
      ((card_flat bs).trans (Nat.mul_le_mul_right _ si)))
  · intro R h
    rcases mem_insert.mp h with rfl | union
    · exact ⟨empty_subset _,Pack.empty _ _⟩
    rcases mem_union.mp union with ha | hb
    · obtain ⟨a,aa,rfl⟩ := mem_image.mp ha
      exact ⟨nbr_sub ..,{N a},by simp,by simpa using sub a aa,by simp⟩
    · obtain ⟨e,ei,hr'⟩ := mem_biUnion.mp hb
      obtain ⟨T,tl,rfl⟩ := mem_image.mp hr'
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp ei).1
      have hT := (get e ei).2.1 T tl
      exact ⟨union_subset (nbr_sub ..) (union_subset (nbr_sub ..) hT.1),
        (Pack.single (sub _ ha)).add ((Pack.single (sub _ hb)).add
          (Pack.single (to_part f uv av pq hT)))⟩
  · intro K hk
    rcases one_or_more f K hk with h | ⟨a,aa,h⟩ | ⟨a,aa,b,ba,ab,x,hx,y,hy,xy,h⟩
    · exact ⟨∅,mem_insert_self ..,h.le⟩
    · exact ⟨N a,mem_insert_of_mem (mem_union.mpr (.inl (mem_image_of_mem _ aa))),h⟩
    · have ei : (a,b) ∈ I := mem_filter.mpr ⟨mem_product.mpr ⟨aa,ba⟩,ab⟩
      obtain ⟨T,tl,st⟩ := (get (a,b) ei).2.2 x hx y hy xy
      refine ⟨N a ∪ (N b ∪ T),?_,h.trans (union_subset_union le_rfl
        (union_subset_union le_rfl st))⟩
      exact mem_insert_of_mem (mem_union.mpr (.inr
        (mem_biUnion.mpr ⟨(a,b),ei,mem_image.mpr ⟨T,tl,rfl⟩⟩)))

theorem level_ok (nn : NN w) (pq : 0 < q) (hr : 2 ≤ m)
    (cap : Weighted.mass w V ≤ m*q) (f : Boundary G D A U)
    (uv : U ⊆ V) (av : A ⊆ V) (sz : A.card ≤ m^2) :
    Menu G (Pack (Piece G w V q) 3) U (m^7) (level G w q m A U) :=
  (level_count nn pq cap f uv av).mono le_rfl (menu_size m A.card hr sz)
    (fun _ h => pack_piece h.2)

end Lemmata.PerfectComm.StabGen.Border
