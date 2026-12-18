module

public import Lemmata.PerfectComm.Deterministic.IntegerSearch
public import Lemmata.PerfectComm.Iterated.Common

@[expose] public section

/-! Explicit packing of disjoint classes. The structural equal-or-disjoint
lemma is from the entry. Here we retain the actual public tables. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} [Labels α] {w : α → ℝ} {a b : ℝ} {U : Finset α}

def trimAux (w : α → ℝ) (a : ℝ) : ℕ → Finset α → Finset α
  | 0,U => U
  | n+1,U =>
    if h : U.Nonempty then
      let S := U.erase (least U h)
      if a ≤ Weighted.mass w S then trimAux w a n S else U
    else U

def trim (w : α → ℝ) (a : ℝ) (U : Finset α) := trimAux w a U.card U

theorem trim_ok (pa : 0 < a) (h : a ≤ Weighted.mass w U) (atom : ∀ x ∈ U, w x ≤ b) :
    trim w a U ⊆ U ∧ a ≤ Weighted.mass w (trim w a U) ∧ Weighted.mass w (trim w a U) ≤ a+b := by
  suffices hh : ∀ n, U.card ≤ n →
      trimAux w a n U ⊆ U ∧ a ≤ Weighted.mass w (trimAux w a n U) ∧ Weighted.mass w (trimAux w a n U) ≤ a+b
    from hh _ le_rfl
  intro n hn
  induction n generalizing U with
  | zero =>
    have := card_pos.mpr (nonempty_mass (pa.trans_le h))
    omega
  | succ n ih =>
    have ne := nonempty_mass (pa.trans_le h)
    rw [trimAux,dite_eq_left ne]
    dsimp only
    split
    next enough =>
      have lo := card_erase_lt_of_mem (least_mem _ ne)
      obtain ⟨sub,yes,bd⟩ := ih enough (fun x hx => atom x (mem_erase.mp hx).2) (by omega)
      exact ⟨sub.trans (erase_subset ..),yes,bd⟩
    next small =>
      refine ⟨le_rfl,h,?_⟩
      have eq : Weighted.mass w (U.erase (least U ne)) + w (least U ne) = Weighted.mass w U :=
        sum_erase_add _ _ (least_mem _ ne)
      linarith only [small,eq,atom _ (least_mem _ ne)]

namespace Bins
variable {G : SimpleGraph α} {V : Finset α} {L : Finset (Finset α)} {q : ℝ} {m : ℕ}

def takeBin (w : α → ℝ) (q : ℝ) (L : Finset (Finset α)) :=
  let B := L.filter fun S => q < Weighted.mass w S
  if e : B.Nonempty then {least B e}
  else trim (Weighted.mass w) q L

theorem bin_ok (nn : NN w) (pq : 0 < q)
    (all : ∀ S ∈ L, Piece G w V q S) (large : q ≤ Weighted.mass (Weighted.mass w) L) :
    takeBin w q L ⊆ L ∧ q ≤ Weighted.mass (Weighted.mass w) (takeBin w q L) ∧
      Piece G w V q ((takeBin w q L).biUnion id) := by
  unfold takeBin
  dsimp only
  split
  next e =>
    obtain ⟨sl,sm⟩ := mem_filter.mp (least_mem _ e)
    refine ⟨singleton_subset_iff.mpr sl,?_,?_⟩
    · simpa only [Weighted.mass,sum_singleton] using sm.le
    · simpa using all _ sl
  next no =>
    have small (S) (hs : S ∈ L) : Weighted.mass w S ≤ q :=
      le_of_not_gt fun h => no ⟨S,mem_filter.mpr ⟨hs,h⟩⟩
    obtain ⟨cl,cm,cu⟩ := trim_ok pq large small
    refine ⟨cl,cm,flat_sub (fun S hs => (all S (cl hs)).1),Or.inr (.inl ?_)⟩
    exact (flat_mass nn _).trans (cu.trans_eq (by ring))

def bundle (w : α → ℝ) (q : ℝ) : ℕ → Finset (Finset α) → Finset (Finset α)
  | 0,L => {L.biUnion id}
  | m+1,L =>
    if q ≤ Weighted.mass (Weighted.mass w) L then
      let C := takeBin w q L
      insert (C.biUnion id) (bundle w q m (L \ C))
    else {L.biUnion id}

theorem bundle_ok (nn : NN w) (pq : 0 < q) (all : ∀ S ∈ L, Piece G w V q S)
    (cap : Weighted.mass (Weighted.mass w) L ≤ m*q) :
    (bundle w q m L).card ≤ m+1 ∧ (∀ U ∈ bundle w q m L, Piece G w V q U) ∧
    ∀ X ∈ L, ∃ U ∈ bundle w q m L, X ⊆ U := by
  have sm (L : Finset (Finset α)) (all : ∀ S ∈ L, Piece G w V q S)
      (small : Weighted.mass (Weighted.mass w) L ≤ q) : Piece G w V q (L.biUnion id) :=
    ⟨flat_sub (fun S hs => (all S hs).1),Or.inr (.inl ((flat_mass nn L).trans (by linarith)))⟩
  induction m generalizing L with
  | zero =>
    rw [bundle]
    refine ⟨by simp,by simpa using sm L all (by push_cast at cap; linarith),?_⟩
    exact fun S hs => ⟨_,mem_singleton_self _,fun x hx => mem_biUnion.mpr ⟨S,hs,hx⟩⟩
  | succ m ih =>
    rw [bundle]
    split
    next enough =>
      let C := takeBin w q L
      obtain ⟨cl,cm,ok⟩ := bin_ok nn pq all enough
      have diff : Weighted.mass (Weighted.mass w) (L \ C) + Weighted.mass (Weighted.mass w) C = Weighted.mass (Weighted.mass w) L := sum_sdiff cl
      push_cast at cap
      obtain ⟨bm,good,hit⟩ := ih (L:=L \ C) (fun S hs => all S (mem_sdiff.mp hs).1)
        (by unfold C at *; linarith)
      refine ⟨(card_insert_le ..).trans (by exact Nat.add_le_add_right bm 1),?_,?_⟩
      · intro S hs
        rcases mem_insert.mp hs with rfl | sb
        · exact ok
        · exact good S sb
      · intro S hs
        by_cases sc : S ∈ C
        · exact ⟨_,mem_insert_self ..,fun x hx => mem_biUnion.mpr ⟨S,sc,hx⟩⟩
        obtain ⟨Z,zb,sz⟩ := hit S (mem_sdiff.mpr ⟨hs,sc⟩)
        exact ⟨Z,mem_insert_of_mem zb,sz⟩
    next notEnough =>
      refine ⟨by simp,by simpa using sm L all (le_of_not_ge notEnough),?_⟩
      exact fun S hs => ⟨_,mem_singleton_self _,fun x hx => mem_biUnion.mpr ⟨S,hs,hx⟩⟩

def collect (G : SimpleGraph α) (w : α → ℝ) (q : ℝ) (m : ℕ) (X Y Z : Finset α) :=
  let pairs := (X ×ˢ Y).filter fun e => G.Adj e.1 e.2
  bundle w q m (pairs.image fun e => Sides.joint G Z e.1 e.2)

variable {A D X Y Z : Finset α} {i j : α}
theorem collect_ok (s : Sides G D A U i j X Y Z)
    (nn : NN w) (pq : 0 < q) (cap : Weighted.mass w V ≤ m*q) (uv : U ⊆ V) :
    let B := collect G w q m X Y Z
    B.card ≤ m+1 ∧ (∀ T ∈ B, Piece G w V q T) ∧
      ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ T ∈ B, Sides.joint G Z x y ⊆ T := by
  let pairs := (X ×ˢ Y).filter fun e => G.Adj e.1 e.2
  let sets := pairs.image fun e => Sides.joint G Z e.1 e.2
  have sub (T) (ht : T ∈ sets) : Piece G w V q T := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    have xx := (mem_product.mp (mem_filter.mp h).1).1
    have tv : Sides.joint G Z x y ⊆ V := (filter_subset ..).trans (s.zu.trans uv)
    exact ⟨tv,Or.inr (.inr ⟨x,uv (s.xu xx),
      fun _ hz => mem_nbr.mpr ⟨tv hz,(Sides.joint_iff.mp hz).2.1⟩⟩)⟩
  have dis (T) (ht : T ∈ sets) (T') (ht' : T' ∈ sets) (ne : T ≠ T') : Disjoint T T' := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨x',y'⟩,h',rfl⟩ := mem_image.mp ht'
    simp only [pairs,mem_filter,mem_product] at h h'
    exact s.exclusive h.1.1 h.1.2 h.2 h'.1.1 h'.1.2 h'.2 ne
  obtain ⟨ll,ok,hit⟩ := bundle_ok nn pq sub
    (disjoint_budget nn cap (fun T h => (sub T h).1) dis)
  refine ⟨ll,ok,?_⟩
  intro x hx y hy adj
  exact hit _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,adj⟩,rfl⟩)

end Bins
end Lemmata.PerfectComm.StabGen
