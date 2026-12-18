module

public import Lemmata.PerfectComm.Iterated.Dominate

/-! Three boundary levels suffice. Choose a root in the small dominating
set adjacent to a member of the clique. All other relevant dominators
then have a walk of length three from the root. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} [Fintype α] {G : SimpleGraph α} {w : α → ℝ}
  {V A B D S U : Finset α} {q : ℝ} {m : ℕ} {a : α}

private lemma level (h : Short G) (nn : NN w) (pq : 0 < q) (hr : 2 ≤ m)
    (cap : Weighted.mass w V ≤ m*q) (uv : U ⊆ V) (av : A ⊆ V) (sz : A.card ≤ m^2)
    (hub : Hub G D) (anti : Anti G D U) (touch : ∀ a ∈ A, ∃ t ∈ D, G.Adj a t) :
    Book G (Pack (Piece G w V q) 3) (shadow G U A) (m^7) ∧
      Anti G (D ∪ A) (U \ shadow G U A) := by
  have dis : Disjoint A U := by
    apply disjoint_left.mpr
    intro v va vu
    obtain ⟨t,td,vt⟩ := touch v va
    exact other (anti t td v vu) vt.symm
  have f : Boundary G D A (shadow G U A) :=
    ⟨excludes_of_hub h hub,anti.sub le_rfl (shadow_sub ..),touch,dis.mono_right (shadow_sub ..),
      fun _ hv => (mem_shadow.mp hv).2⟩
  refine ⟨boundary_book nn pq hr cap f ((shadow_sub ..).trans uv) av sz,?_⟩
  intro x hx y hy
  rcases mem_union.mp hx with xd | xa
  · exact anti x xd y (mem_sdiff.mp hy).1
  · exact shadow_avoid dis x xa y hy

private lemma three_levels (h : Short G) (nn : NN w) (pq : 0 < q) (hr : 2 ≤ m)
    (cap : Weighted.mass w V ≤ m*q) (av : a ∈ V)
    (asub : A ⊆ V) (bsub : B ⊆ V) (ssub : S ⊆ V)
    (asz : A.card ≤ m^2) (bsz : B.card ≤ m^2) (ssz : S.card ≤ m^2)
    (pa : ∀ x ∈ A, G.Adj a x) (pb : ∀ y ∈ B, ∃ x ∈ A, G.Adj x y)
    (ps : ∀ z ∈ S, ∃ y ∈ B, G.Adj y z) :
    Book G (Pack (Piece G w V q) 11)
      (({a} ∪ nbr G V a) ∪ shadow G V S) (m^21) := by
  let T := {a} ∪ nbr G V a
  let R := V \ T
  have rv : R ⊆ V := sdiff_subset
  have hub₀ : Hub G {a} := ⟨a,mem_singleton_self _,fun _ hx => .inl (mem_singleton.mp hx)⟩
  have anti : Anti G {a} R := by
    intro x hx y hy
    obtain ⟨yv,yn⟩ := mem_sdiff.mp hy
    have eq := mem_singleton.mp hx
    subst x
    exact (G.compl_adj _ _).mpr ⟨fun e => yn (mem_union.mpr (.inl (mem_singleton.mpr e.symm))),
      fun ay => yn (mem_union.mpr (.inr (mem_nbr.mpr ⟨yv,ay⟩)))⟩
  obtain ⟨first,anti₁⟩ := level h nn pq hr cap rv asub asz hub₀ anti
    (fun x hx => ⟨a,mem_singleton_self _,(pa x hx).symm⟩)
  have hub₁ : Hub G ({a} ∪ A) := by
    refine ⟨a,mem_union.mpr (.inl (mem_singleton_self _)),?_⟩
    intro x hx
    rcases mem_union.mp hx with e | xa
    · exact .inl (mem_singleton.mp e)
    · exact .inr (.inl (pa x xa))
  let R₁ := R \ shadow G R A
  have r₁v : R₁ ⊆ V := sdiff_subset.trans rv
  obtain ⟨second,anti₂⟩ := level h nn pq hr cap r₁v bsub bsz hub₁ anti₁ (by
    intro y hy
    obtain ⟨x,xa,xy⟩ := pb y hy
    exact ⟨x,mem_union.mpr (.inr xa),xy.symm⟩)
  have hub₂ : Hub G (({a} ∪ A) ∪ B) := by
    have sub : {a} ∪ A ⊆ ({a} ∪ A) ∪ B := subset_union_left
    refine ⟨a,sub (mem_union.mpr (.inl (mem_singleton_self _))),?_⟩
    intro y hy
    rcases mem_union.mp hy with old | yb
    · rcases mem_union.mp old with e | ya
      · exact .inl (mem_singleton.mp e)
      · exact .inr (.inl (pa y ya))
    · obtain ⟨x,xa,xy⟩ := pb y yb
      exact .inr (.inr ⟨x,sub (mem_union.mpr (.inr xa)),pa x xa,xy⟩)
  let R₂ := R₁ \ shadow G R₁ B
  have r₂v : R₂ ⊆ V := sdiff_subset.trans r₁v
  obtain ⟨third,_⟩ := level h nn pq hr cap r₂v ssub ssz hub₂ anti₂ (by
    intro z hz
    obtain ⟨y,yb,yz⟩ := ps z hz
    exact ⟨y,mem_union.mpr (.inr yb),yz.symm⟩)
  have initial : Book G (Pack (Piece G w V q) 2) T 1 := by
    have one : Piece G w V q {a} := ⟨singleton_subset_iff.mpr av,.inl (by simp)⟩
    have star : Piece G w V q (nbr G V a) := ⟨nbr_sub ..,.inr (.inr ⟨a,av,le_rfl⟩)⟩
    exact Book.fixed ((Pack.single one).add (Pack.single star)) le_rfl
  apply (initial.merge (first.merge (second.merge third))).restrict _ (by ring_nf; exact le_rfl)
  intro v hv
  by_cases vt : v ∈ T
  · exact mem_union.mpr (.inl vt)
  obtain ⟨vv,z,zs,zv⟩ := mem_shadow.mp ((mem_union.mp hv).resolve_left vt)
  apply mem_union.mpr
  right
  by_cases va : v ∈ shadow G R A
  · exact mem_union.mpr (.inl va)
  apply mem_union.mpr
  right
  by_cases vb : v ∈ shadow G R₁ B
  · exact mem_union.mpr (.inl vb)
  exact mem_union.mpr (.inr (mem_shadow.mpr
    ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨vv,vt⟩,va⟩,vb⟩,z,zs,zv⟩))

private def reach (G : SimpleGraph α) (V S : Finset α) (a : α) :=
  S.filter fun z => ∃ x ∈ V, ∃ y ∈ V, G.Adj a x ∧ G.Adj x y ∧ G.Adj y z

private def fromRoot (G : SimpleGraph α) (V S : Finset α) (a : α) :=
  ({a} ∪ nbr G V a) ∪ shadow G V (reach G V S a)

private lemma root_book (h : Short G) (nn : NN w) (pq : 0 < q) (hr : 2 ≤ m)
    (cap : Weighted.mass w V ≤ m*q) (av : a ∈ V)
    (sv : S ⊆ V) (sz : S.card ≤ m^2) :
    Book G (Pack (Piece G w V q) 11) (fromRoot G V S a) (m^21) := by
  let I := reach G V S a
  have ins : I ⊆ S := filter_subset ..
  have il := (card_le_card ins).trans sz
  have ex (z) (hz : z ∈ I) :
      ∃ x y, x ∈ V ∧ y ∈ V ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y z := by
    obtain ⟨x,xv,y,yv,h⟩ := (mem_filter.mp hz).2
    exact ⟨x,y,xv,yv,h⟩
  have : Nonempty α := ⟨a⟩
  choose! x y xv yv ax xy yz using ex
  have xx (z) (hz : z ∈ I) : x z ∈ I.image x := mem_image_of_mem x hz
  have yy (z) (hz : z ∈ I) : y z ∈ I.image y := mem_image_of_mem y hz
  refine three_levels (A:=I.image x) (B:=I.image y) h nn pq hr cap av ?_ ?_ (ins.trans sv)
    (card_image_le.trans il) (card_image_le.trans il) il ?_ ?_
    (fun z hz => ⟨y z,yy z hz,yz z hz⟩)
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact xv z hz
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact yv z hz
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact ax z hz
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact ⟨x z,xx z hz,xy z hz⟩

theorem high_book (h : Short G) (nn : NN w) (pq : 0 < q) (hr : 2 ≤ m)
    (cap : Weighted.mass w V ≤ m*q) :
    Book G (Pack (Piece G w V q) 12) (hot G w V q) (m^23) := by
  obtain ⟨S,sv,sz,left⟩ := dominate G nn pq (by omega) cap
  let H := hot G w V q
  let Z := H \ shadow G V S
  have low : Piece G w V q Z :=
    ⟨sdiff_subset.trans (hot_sub ..),.inr (.inl (left.trans (by linarith)))⟩
  have extra : Book G (Pack (Piece G w V q) 1) Z 1 :=
    Book.fixed (Pack.single low) le_rfl
  by_cases empty : S = ∅
  · apply (extra.widen (by decide : 1 ≤ 12) (Nat.one_le_pow 23 m (by omega))).restrict _ le_rfl
    intro x hx
    exact mem_sdiff.mpr ⟨hx,by simp [empty,shadow]⟩
  have first : Book G (Pack (Piece G w V q) 11) (shadow G V S) (m^2*m^21) := by
    apply Book.select S (fromRoot G V S) sz
      (fun a ha => root_book h nn pq hr cap (sv ha) sv sz)
    intro K hk
    by_cases no : K ∩ shadow G V S = ∅
    · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
      exact ⟨a,ha,by simp [no]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr no
    obtain ⟨xk,xs⟩ := mem_inter.mp hx
    obtain ⟨xv,a,aa,ax⟩ := mem_shadow.mp xs
    refine ⟨a,aa,?_⟩
    intro y hy
    obtain ⟨yk,ys⟩ := mem_inter.mp hy
    obtain ⟨yv,z,zs,zy⟩ := mem_shadow.mp ys
    by_cases e : x = y
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_nbr.mpr ⟨yv,e ▸ ax⟩))))
    · have hz : z ∈ reach G V S a :=
        mem_filter.mpr ⟨zs,x,xv,y,yv,ax,hk xk yk e,zy.symm⟩
      exact mem_union.mpr (.inr (mem_shadow.mpr ⟨yv,z,hz,zy⟩))
  apply (first.merge extra).restrict _ (by ring_nf; exact le_rfl)
  intro x hx
  by_cases hs : x ∈ shadow G V S
  · exact mem_union.mpr (.inl hs)
  · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hx,hs⟩))

end Lemmata.PerfectComm.Iterated
