module

public import Lemmata.PerfectComm.Iterated.Bins

/-! For a fixed pair of boundary indices, the sets of common neighbors
on the earlier levels are equal or disjoint. This lets us work directly
with the distinct sets, without explicitly computing components. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {q : ℝ} {m : ℕ}
  {V A D U X Y Z : Finset α} {a b x y x' y' z : α}

structure Boundary (G : SimpleGraph α) (D A U : Finset α) : Prop where
  excluded : ExcludesFork G D
  anti : Anti G D U
  touch : ∀ a ∈ A, ∃ t ∈ D, G.Adj a t
  dis : Disjoint A U
  cover : ∀ x ∈ U, ∃ a ∈ A, G.Adj a x

lemma Boundary.other (f : Boundary G D A U) (aa : a ∈ A) (xu : x ∈ U) (no : ¬G.Adj a x) :
    Gᶜ.Adj a x := (G.compl_adj _ _).mpr
  ⟨fun e => disjoint_left.mp f.dis aa (e.symm ▸ xu),no⟩

structure Sides (G : SimpleGraph α) (D A U : Finset α) (a b : α)
    (X Y Z : Finset α) : Prop extends Boundary G D A U where
  left : a ∈ A
  right : b ∈ A
  xu : X ⊆ U
  yu : Y ⊆ U
  zu : Z ⊆ U
  first : ∀ x ∈ X, G.Adj a x ∧ Gᶜ.Adj b x
  second : ∀ y ∈ Y, G.Adj b y ∧ Gᶜ.Adj a y
  miss : ∀ z ∈ Z, Gᶜ.Adj a z ∧ Gᶜ.Adj b z
  before : ∀ z ∈ Z, ∃ c ∈ A, G.Adj c z ∧
    (∀ x ∈ X, Gᶜ.Adj c x) ∧ (∀ y ∈ Y, Gᶜ.Adj c y)

namespace Sides
variable (s : Sides G D A U a b X Y Z)
include s

lemma swap : Sides G D A U b a Y X Z := by
  refine ⟨s.toBoundary,s.right,s.left,s.yu,s.xu,s.zu,s.second,s.first,
    fun z hz => (s.miss z hz).symm,?_⟩
  intro z hz
  obtain ⟨c,hc,cz,l,r⟩ := s.before z hz
  exact ⟨c,hc,cz,r,l⟩

lemma cross (xx : x ∈ X) (yy : y ∈ Y) (xy : G.Adj x y)
    (hx : x' ∈ X) (hy : y' ∈ Y) (zz : z ∈ Z)
    (xz : G.Adj x' z) (yz : G.Adj y' z) : G.Adj x' y' :=
  boundary_triangle_of_exclusion s.excluded (s.touch a s.left) (s.touch b s.right) s.anti
    (s.xu xx) (s.yu yy) (s.xu hx) (s.zu zz) (s.yu hy)
    (s.first _ xx).1 xy (s.second _ yy).1 (s.second _ yy).2 (s.first _ xx).2
    (s.first _ hx).1 xz yz.symm (s.second _ hy).1
    (s.miss _ zz).1 (s.second _ hy).2 (s.first _ hx).2 (s.miss _ zz).2

lemma transfer (xx : x ∈ X) (hx : x' ∈ X) (yy : y ∈ Y) (zz : z ∈ Z)
    (xz : G.Adj x z) (xy : G.Adj x' y) (yz : G.Adj y z) : G.Adj x' z := by
  obtain ⟨c,hc,cz,l,r⟩ := s.before z zz
  exact boundary_triangle_of_exclusion s.excluded (s.touch a s.left) (s.touch c hc) s.anti
    (s.xu xx) (s.zu zz) (s.xu hx) (s.yu yy) (s.zu zz)
    (s.first _ xx).1 xz cz (s.miss _ zz).1 (l x xx)
    (s.first _ hx).1 xy yz cz (s.second _ yy).2 (s.miss _ zz).1 (l x' hx) (r y yy)

omit s in
def joint (G : SimpleGraph α) (Z : Finset α) (x y : α) :=
  Z.filter fun z => G.Adj x z ∧ G.Adj y z

omit s in
@[simp] lemma joint_iff : z ∈ joint G Z x y ↔ z ∈ Z ∧ G.Adj x z ∧ G.Adj y z := mem_filter

lemma carry (xx : x ∈ X) (yy : y ∈ Y) (hx : x' ∈ X) (hy : y' ∈ Y)
    (xy : G.Adj x' y) (xy' : G.Adj x' y') :
    joint G Z x y ⊆ joint G Z x' y' := by
  intro u hu
  obtain ⟨uz,xu,yu⟩ := joint_iff.mp hu
  have xu' := s.transfer xx hx yy uz xu xy yu
  have yu' := s.swap.transfer yy hy hx uz yu xy'.symm xu'
  exact joint_iff.mpr ⟨uz,xu',yu'⟩

lemma exclusive (xx : x ∈ X) (yy : y ∈ Y) (xy : G.Adj x y)
    (hx : x' ∈ X) (hy : y' ∈ Y) (xy' : G.Adj x' y')
    (ne : joint G Z x y ≠ joint G Z x' y') :
    Disjoint (joint G Z x y) (joint G Z x' y') := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨vz,xv,yv⟩ := joint_iff.mp hv
  obtain ⟨_,xv',yv'⟩ := joint_iff.mp hv'
  exact ne (Subset.antisymm
    (s.carry xx yy hx hy (s.cross xx yy xy hx yy vz xv' yv) xy')
    (s.carry hx hy xx yy (s.cross xx yy xy xx hy vz xv yv') xy))

lemma collect (nn : NN w) (pq : 0 < q) (cap : Weighted.mass w V ≤ m*q) (uv : U ⊆ V) :
    ∃ L : Finset (Finset α), L.card ≤ m+1 ∧ (∀ T ∈ L, Piece G w V q T) ∧
      ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ T ∈ L, joint G Z x y ⊆ T := by
  let pairs := (X ×ˢ Y).filter fun e => G.Adj e.1 e.2
  let sets := pairs.image fun e => joint G Z e.1 e.2
  have sub (T) (ht : T ∈ sets) : Piece G w V q T := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    have xx := (mem_product.mp (mem_filter.mp h).1).1
    have tv : joint G Z x y ⊆ V := (filter_subset ..).trans (s.zu.trans uv)
    exact ⟨tv,Or.inr (.inr ⟨x,uv (s.xu xx),
      fun _ hz => mem_nbr.mpr ⟨tv hz,(joint_iff.mp hz).2.1⟩⟩)⟩
  have dis (T) (ht : T ∈ sets) (T') (ht' : T' ∈ sets) (ne : T ≠ T') : Disjoint T T' := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨x',y'⟩,h',rfl⟩ := mem_image.mp ht'
    simp only [pairs,mem_filter,mem_product] at h h'
    exact s.exclusive h.1.1 h.1.2 h.2 h'.1.1 h'.1.2 h'.2 ne
  obtain ⟨L,ll,ok,hit⟩ := bundle nn pq sub
    (disjoint_budget nn cap (fun T h => (sub T h).1) dis)
  refine ⟨L,ll,ok,?_⟩
  intro x hx y hy adj
  exact hit _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,adj⟩,rfl⟩)

end Sides
end Lemmata.PerfectComm.Iterated
