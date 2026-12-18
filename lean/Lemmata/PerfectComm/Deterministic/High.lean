module

public import Lemmata.PerfectComm.Deterministic.Boundary
public import Lemmata.PerfectComm.Multi.High

@[expose] public section

/-! Generating the high-degree table. The three boundary levels follow
PerfectComm.Iterated.High. The roots, paths and bins are chosen by fixed
procedures on public data. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.High
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} [Fintype α] [Labels α] {G : SimpleGraph α} {w : α → ℝ}
  {V A B D S U : Finset α} {q : ℝ} {m r : ℕ} {a : α}

def one (G : SimpleGraph α) (w : α → ℝ) (q : ℝ) (m : ℕ) (A U : Finset α) :=
  Border.level G w q m A (shadow G U A)

private lemma level (h : ∀ D, Hub G D → ExcludesFork G D) (nn : NN w) (pq : 0 < q)
    (cap : Weighted.mass w V ≤ m*q) (uv : U ⊆ V) (av : A ⊆ V) (sz : A.card ≤ r)
    (hub : Hub G D) (anti : Anti G D U) (touch : ∀ a ∈ A, ∃ t ∈ D, G.Adj a t) :
    Menu G (Pack (Border.Part G w V q) 3) (shadow G U A)
      (Border.choices r m) (one G w q m A U) ∧
      Anti G (D ∪ A) (U \ shadow G U A) := by
  have dis : Disjoint A U := by
    apply disjoint_left.mpr
    intro v va vu
    obtain ⟨t,td,vt⟩ := touch v va
    exact other (anti t td v vu) vt.symm
  have f : Boundary G D A (shadow G U A) :=
    ⟨h D hub,anti.sub le_rfl (shadow_sub ..),touch,dis.mono_right (shadow_sub ..),
      fun _ hv => (mem_shadow.mp hv).2⟩
  have count : Border.choices A.card m ≤ Border.choices r m := by
    unfold Border.choices
    gcongr
  refine ⟨(Border.level_count nn pq cap f ((shadow_sub ..).trans uv) av).mono
    le_rfl count (fun _ z => z.2),?_⟩
  intro x hx y hy
  rcases mem_union.mp hx with xd | xa
  · exact anti x xd y (mem_sdiff.mp hy).1
  · exact shadow_avoid dis x xa y hy

def three (G : SimpleGraph α) (w : α → ℝ) (q : ℝ) (m : ℕ) (V : Finset α)
    (a : α) (A B S : Finset α) :=
  let T := {a} ∪ nbr G V a
  let R := V \ T
  let R₁ := R \ shadow G R A
  let R₂ := R₁ \ shadow G R₁ B
  Menu.cross {T} (Menu.cross (one G w q m A R)
    (Menu.cross (one G w q m B R₁) (one G w q m S R₂)))

/-- A root and its neighborhood cost one name. Keep the nine other pieces
separate for the deterministic merge's rooted output. -/
def Rooted (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) (a : α) (R : Finset α) :=
  ∃ X, Pack (Border.Part G w V q) 9 X ∧ R = ({a} ∪ nbr G V a) ∪ X

private lemma three_levels (h : ∀ D, Hub G D → ExcludesFork G D) (nn : NN w) (pq : 0 < q)
    (cap : Weighted.mass w V ≤ m*q)
    (asub : A ⊆ V) (bsub : B ⊆ V) (ssub : S ⊆ V)
    (asz : A.card ≤ r) (bsz : B.card ≤ r) (ssz : S.card ≤ r)
    (pa : ∀ x ∈ A, G.Adj a x) (pb : ∀ y ∈ B, ∃ x ∈ A, G.Adj x y)
    (ps : ∀ z ∈ S, ∃ y ∈ B, G.Adj y z) :
    Menu G (Rooted G w V q a)
      (({a} ∪ nbr G V a) ∪ shadow G V S) ((Border.choices r m)^3) (three G w q m V a A B S) := by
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
  obtain ⟨first,anti₁⟩ := level h nn pq cap rv asub asz hub₀ anti
    (fun x hx => ⟨a,mem_singleton_self _,(pa x hx).symm⟩)
  have hub₁ : Hub G ({a} ∪ A) := by
    refine ⟨a,mem_union.mpr (.inl (mem_singleton_self _)),?_⟩
    intro x hx
    rcases mem_union.mp hx with e | xa
    · exact .inl (mem_singleton.mp e)
    · exact .inr (.inl (pa x xa))
  let R₁ := R \ shadow G R A
  have r₁v : R₁ ⊆ V := sdiff_subset.trans rv
  obtain ⟨second,anti₂⟩ := level h nn pq cap r₁v bsub bsz hub₁ anti₁ (by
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
  obtain ⟨third,_⟩ := level h nn pq cap r₂v ssub ssz hub₂ anti₂ (by
    intro z hz
    obtain ⟨y,yb,yz⟩ := ps z hz
    exact ⟨y,mem_union.mpr (.inr yb),yz.symm⟩)
  have initial : Menu G (fun X => X = T) T 1 {T} := Menu.fixed rfl le_rfl
  have merged := initial.join (first.merge (second.merge third))
    (R:=Rooted G w V q a) (fun _ X ht hx => ⟨X,hx,by rw [ht]⟩)
  apply merged.restrict _ (by ring_nf; exact le_rfl)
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

def reach (G : SimpleGraph α) (V S : Finset α) (a : α) :=
  S.filter fun z => ∃ x ∈ V, ∃ y ∈ V, G.Adj a x ∧ G.Adj x y ∧ G.Adj y z

def fromRoot (G : SimpleGraph α) (V S : Finset α) (a : α) :=
  ({a} ∪ nbr G V a) ∪ shadow G V (reach G V S a)


def paths (G : SimpleGraph α) (V : Finset α) (a z : α) :=
  ((V ×ˢ V).filter fun t => G.Adj a t.1 ∧ G.Adj t.1 t.2 ∧ G.Adj t.2 z).image toLex

def path (G : SimpleGraph α) (V : Finset α) (a z : α) :=
  let P := paths G V a z
  if e : P.Nonempty then ofLex (least P e) else (a,a)

def root (G : SimpleGraph α) (w : α → ℝ) (q : ℝ) (m : ℕ) (V S : Finset α) (a : α) :=
  let I := reach G V S a
  three G w q m V a (I.image fun z => (path G V a z).1)
    (I.image fun z => (path G V a z).2) I

theorem root_count (h : ∀ D, Hub G D → ExcludesFork G D) (nn : NN w) (pq : 0 < q)
    (cap : Weighted.mass w V ≤ m*q)
    (sv : S ⊆ V) (sz : S.card ≤ r) :
    Menu G (Rooted G w V q a) (fromRoot G V S a) ((Border.choices r m)^3) (root G w q m V S a) := by
  let I := reach G V S a
  have ins : I ⊆ S := filter_subset ..
  have il := (card_le_card ins).trans sz
  let x (z : α) := (path G V a z).1
  let y (z : α) := (path G V a z).2
  have ex (z) (hz : z ∈ I) :
      (x z ∈ V ∧ y z ∈ V) ∧ G.Adj a (x z) ∧ G.Adj (x z) (y z) ∧ G.Adj (y z) z := by
    obtain ⟨i,iv,j,jv,ai,ij,jz⟩ := (mem_filter.mp hz).2
    have ne : (paths G V a z).Nonempty :=
      ⟨_,mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨iv,jv⟩,ai,ij,jz⟩,rfl⟩⟩
    obtain ⟨t,ht,eq⟩ := mem_image.mp (least_mem _ ne)
    simp only [x,y,path,dite_eq_left ne,← eq,ofLex_toLex]
    exact ⟨mem_product.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have xx (z) (hz : z ∈ I) : x z ∈ I.image x := mem_image_of_mem x hz
  have yy (z) (hz : z ∈ I) : y z ∈ I.image y := mem_image_of_mem y hz
  refine three_levels (A:=I.image x) (B:=I.image y) h nn pq cap ?_ ?_ (ins.trans sv)
    (card_image_le.trans il) (card_image_le.trans il) il ?_ ?_
    (fun z hz => ⟨y z,yy z hz,(ex z hz).2.2.2⟩)
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (ex z hz).1.1
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact (ex z hz).1.2
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (ex z hz).2.1
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact ⟨x z,xx z hz,(ex z hz).2.2.1⟩


private lemma root_book (h : Short G) (nn : NN w) (pq : 0 < q) (hr : 2 ≤ m)
    (cap : Weighted.mass w V ≤ m*q) (av : a ∈ V)
    (sv : S ⊆ V) (sz : S.card ≤ m^2) :
    Menu G (Pack (Piece G w V q) 11) (fromRoot G V S a) (m^21) (root G w q m V S a) := by
  apply (root_count (fun _ => excludes_of_hub h) nn pq cap sv sz).mono le_rfl
  · have le : Border.choices (m^2) m ≤ m^7 := Border.menu_size _ _ hr le_rfl
    exact (Nat.pow_le_pow_left le 3).trans_eq (by ring)
  · rintro _ ⟨X,pack,rfl⟩
    have single : Piece G w V q {a} := ⟨singleton_subset_iff.mpr av,.inl (by simp)⟩
    have star : Piece G w V q (nbr G V a) := ⟨nbr_sub ..,.inr (.inr ⟨a,av,le_rfl⟩)⟩
    exact ((Pack.single single).add (Pack.single star)).add (Border.pack_piece pack)

def table (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) (m : ℕ) :=
  let S := Dom.centers G w V q m
  let Z := hot G w V q \ shadow G V S
  if S = ∅ then {Z}
  else Menu.cross (S.biUnion (root G w q m V S)) {Z}

theorem table_ok (h : Short G) (nn : NN w) (pq : 0 < q) (hr : 2 ≤ m)
    (cap : Weighted.mass w V ≤ m*q) :
    Menu G (Pack (Piece G w V q) 12) (hot G w V q) (m^23) (table G w V q m) := by
  let S := Dom.centers G w V q m
  obtain ⟨sv,sz,left⟩ := Dom.centers_ok G nn pq (by omega) cap
  let H := hot G w V q
  let Z := H \ shadow G V S
  have low : Piece G w V q Z :=
    ⟨sdiff_subset.trans (hot_sub ..),.inr (.inl (left.trans (by linarith)))⟩
  have extra : Menu G (Pack (Piece G w V q) 1) Z 1 {Z} :=
    Menu.fixed (Pack.single low) le_rfl
  change Menu _ _ _ _ (if S = ∅ then {Z} else Menu.cross (S.biUnion (root G w q m V S)) {Z})
  by_cases empty : S = ∅
  · rw [ite_eq_left empty]
    apply (extra.widen (by decide : 1 ≤ 12) (Nat.one_le_pow 23 m (by omega))).restrict _ le_rfl
    intro x hx
    exact mem_sdiff.mpr ⟨hx,by simp [empty,shadow]⟩
  rw [ite_eq_right empty]
  have first : Menu G (Pack (Piece G w V q) 11) (shadow G V S) (m^2*m^21) (S.biUnion (root G w q m V S)) := by
    apply Menu.select S (fromRoot G V S) (root G w q m V S) sz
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

end Lemmata.PerfectComm.StabGen.High
