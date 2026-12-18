module

public import Lemmata.BoundedIndependence.Stable.Lower
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Odd subdivisions. Each edge has ℓ+1 ordered pairs of new vertices. A path
whose endpoints are both used must leave a pair empty. Charge that pair to
its left endpoint. This preserves exact binary-objective slacks, not ratios. -/
noncomputable section
open Finset Lemmata.ExtendedFormulations
open scoped Classical
namespace Stable
variable {N : ℕ} (G : SimpleGraph (Fin N))

def edges : Finset (Fin N × Fin N) := univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
abbrev Edge := ↥(edges G)

theorem edge_adj (e : Edge G) : G.Adj e.val.1 e.val.2 := (mem_filter.mp e.property).2.2

theorem of_edges {s : Finset (Fin N)} (h : ∀ e : Edge G, e.val.1 ∈ s → e.val.2 ∉ s) :
    IsIndependentSet G s := by
  intro x hx y hy he
  rcases lt_or_gt_of_ne he.ne with hlt | hgt
  · exact h ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hlt,he⟩⟩ hx hy
  · exact h ⟨(y,x),mem_filter.mpr ⟨mem_univ _,hgt,he.symm⟩⟩ hy hx

theorem sparse {D : ℕ} (hb : Bounded G D) : Fintype.card (Edge G) ≤ N*D := by
  let f (i : Fin N) := (univ.filter fun j => G.Adj i j).image (Prod.mk i)
  have he : edges G ⊆ univ.biUnion f := by
    rintro ⟨i,j⟩ h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩,rfl⟩⟩
  rw [Fintype.card_coe]
  exact (card_le_card he).trans ((card_biUnion_le_card_mul _ _ D
    (fun i _ => card_image_le.trans (hb i))).trans (by simp))

namespace Odd
variable (ℓ : ℕ)
abbrev Slot := Edge G × Fin (ℓ+1)
abbrev Node := Fin N ⊕ (Slot G ℓ × Bool)

inductive Link : Node G ℓ → Node G ℓ → Prop where
  | left (e : Edge G) : Link (.inl e.val.1) (.inr ((e,0),false))
  | pair (p : Slot G ℓ) : Link (.inr (p,false)) (.inr (p,true))
  | next (e : Edge G) (i : Fin ℓ) : Link (.inr ((e,i.castSucc),true)) (.inr ((e,i.succ),false))
  | right (e : Edge G) : Link (.inr ((e,Fin.last ℓ),true)) (.inl e.val.2)

def graph : SimpleGraph (Node G ℓ) where
  Adj x y := Link G ℓ x y ∨ Link G ℓ y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    constructor
    intro x h
    have hl : ∀ a b, Link G ℓ a b → a ≠ b := by intro a b hab; cases hab <;> simp
    exact h.elim (fun h => hl _ _ h rfl) (fun h => hl _ _ h rfl)

def row (W : Finset (Fin N)) : Finset (Node G ℓ) := W.disjSum univ

def added (s : Sol G) : Finset (Slot G ℓ × Bool) :=
  univ.image fun p => (p,decide (p.1.val.1 ∈ s.val))

lemma in_added (s : Sol G) (p : Slot G ℓ) (b : Bool) :
    (p,b) ∈ added G ℓ s ↔ decide (p.1.val.1 ∈ s.val) = b := by simp [added]

def extend (s : Sol G) : Sol (graph G ℓ) := by
  let S := s.val.disjSum (added G ℓ s)
  have safe : ∀ x y, Link G ℓ x y → x ∈ S → y ∉ S := by
    intro x y he
    cases he with
    | left e => simp [S,in_added]
    | pair p => simp [S,in_added]
    | next e i => simp [S,in_added]
    | right e => simpa [S,in_added] using (fun h h' => s.property _ h _ h' (edge_adj G e) :
          e.val.1 ∈ s.val → e.val.2 ∉ s.val)
  exact ⟨S,fun x hx y hy he => he.elim (fun h => safe _ _ h hx hy) (fun h => safe _ _ h hy hx)⟩

lemma split (W : Finset (Fin N)) (S : Finset (Node G ℓ)) :
    (S ∩ row G ℓ W).card = (S.toLeft ∩ W).card + S.toRight.card := by
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp [row]

lemma exact_value (s : Sol G) (W : Finset (Fin N)) :
    value (graph G ℓ) (row G ℓ W) (extend G ℓ s) = value G W s + Fintype.card (Slot G ℓ) := by
  have ha : (added G ℓ s).card = Fintype.card (Slot G ℓ) := by
    rw [added,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),card_univ]
  simp only [value,split,extend,toLeft_disjSum,toRight_disjSum,ha,Nat.cast_add]

variable (s : Sol (graph G ℓ))
def used := s.val.toRight.image Prod.fst

theorem hole (e : Edge G) (hl : e.val.1 ∈ s.val.toLeft) (hr : e.val.2 ∈ s.val.toLeft) :
    ∃ i, (e,i) ∉ used G ℓ s := by
  by_contra! h
  have full (i) : ∃ b, Sum.inr ((e,i),b) ∈ s.val := by
    obtain ⟨⟨p,b⟩,hp,he⟩ := mem_image.mp (h i)
    change p = (e,i) at he
    subst p
    exact ⟨b,mem_toRight.mp hp⟩
  have step (i : Fin (ℓ+1)) : Sum.inr ((e,i),true) ∈ s.val := by
    induction i using Fin.induction with
    | zero =>
      obtain ⟨b,hb⟩ := full 0
      cases b
      · exact (s.property _ (mem_toLeft.mp hl) _ hb (Or.inl (.left e))).elim
      · exact hb
    | succ i ih =>
      obtain ⟨b,hb⟩ := full i.succ
      cases b
      · exact (s.property _ ih _ hb (Or.inl (.next e i))).elim
      · exact hb
  exact s.property _ (step (Fin.last ℓ)) _ (mem_toLeft.mp hr) (Or.inl (.right e))

lemma charge (W : Finset (Fin N)) : value (graph G ℓ) (row G ℓ W) s ≤
    independentSetOpt G W + Fintype.card (Slot G ℓ) := by
  let U := used G ℓ s
  let X := s.val.toLeft ∩ W
  let R := (univ \ U).image (fun p => p.1.val.1)
  have hi : IsIndependentSet G (X \ R) := by
    apply of_edges
    intro e ha hb
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    obtain ⟨i,hh⟩ := hole G ℓ s e (mem_inter.mp ha).1 (mem_inter.mp (mem_sdiff.mp hb).1).1
    exact hna (mem_image.mpr ⟨(e,i),mem_sdiff.mpr ⟨mem_univ _,hh⟩,rfl⟩)
  have hc : s.val.toRight.card = U.card := by
    symm
    apply card_image_of_injOn
    rintro ⟨p,b⟩ hb ⟨q,c⟩ hc he
    change p = q at he
    subst q
    have hb' := mem_toRight.mp hb
    have hc' := mem_toRight.mp hc
    cases b <;> cases c
    · rfl
    · exact (s.property _ hb' _ hc' (Or.inl (.pair p))).elim
    · exact (s.property _ hc' _ hb' (Or.inl (.pair p))).elim
    · rfl
  have hsize : X.card + U.card ≤ (X \ R).card + Fintype.card (Slot G ℓ) := by
    have h₁ : R.card ≤ (univ \ U).card := card_image_le
    have h₂ := card_sdiff_add_card_eq_card (subset_univ U)
    rw [card_univ] at h₂
    have h₃ := card_le_card (show X ∩ R ⊆ R from inter_subset_right)
    have h₄ := card_sdiff_add_card_inter X R
    omega
  have hopt := le_independentSetOpt G W ⟨X \ R,hi⟩
  change (((X \ R) ∩ W).card : ℝ) ≤ _ at hopt
  rw [inter_eq_left.mpr (sdiff_subset.trans inter_subset_right)] at hopt
  rw [value,split,hc]
  exact le_trans (Nat.cast_le.mpr hsize) (by rw [Nat.cast_add]; gcongr)

lemma optimum (W : Finset (Fin N)) : independentSetOpt (graph G ℓ) (row G ℓ W) =
    independentSetOpt G W + Fintype.card (Slot G ℓ) := by
  refine le_antisymm (upper _ (fun t => charge G ℓ t W)) ?_
  obtain ⟨x,hx,he⟩ := exists_independentSet_eq G W
  rw [← he]
  exact (exact_value G ℓ ⟨x,hx⟩ W).symm.trans_le (le_independentSetOpt _ _ _)

/-- The full factor-one slack table occurs unchanged in the subdivision. -/
theorem preserve : table G 1 = (table (graph G ℓ) 1).submatrix (row G ℓ) (extend G ℓ) := by
  ext W x
  simp only [table,Matrix.submatrix_apply,one_mul,optimum,exact_value,add_sub_add_right_eq_sub]

theorem monotone : fcIndependentSet G 1 ≤ fcIndependentSet (graph G ℓ) 1 ∧
    fcSD G 1 ≤ fcSD (graph G ℓ) 1 := by
  apply Proof.map_reduction one_ne_zero one_ne_zero (value G) _ _ (value (graph G ℓ)) _ _
    (row G ℓ) (extend G ℓ) (fun _ => 1) (fun _ => 0)
  intro W _
  refine ⟨fun t => by simpa only [one_mul,value] using le_independentSetOpt _ (row G ℓ W) t,
    zero_le_one,le_rfl,fun x => ?_⟩
  simp only [one_mul,add_zero,optimum,exact_value,add_sub_add_right_eq_sub]
end Odd

/-- Braun–Fiorini–Pokutta Conjecture 5.1, with maximum degree bounded,
every sufficiently large template order, and all subdivision parameters. -/
theorem sparse_graph_conjecture : ∃ (D : ℕ) (c : ℝ), 0 < c ∧ ∃ N₀, ∀ n : ℕ, N₀ ≤ n →
    ∃ T : SimpleGraph (Fin n), Bounded T D ∧ Fintype.card (Edge T) ≤ n*D ∧ ∀ ℓ : ℕ,
      (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcIndependentSet (Odd.graph T ℓ) 1 ∧
      (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcSD (Odd.graph T ℓ) 1 := by
  obtain ⟨D,c,hc,N₀,h⟩ := exponential 1 le_rfl
  refine ⟨D,c,hc,N₀,fun n hn => ?_⟩
  obtain ⟨T,ht,_,hs,hl⟩ := h n hn
  exact ⟨T,ht,sparse T ht,fun ℓ => ⟨hl.trans (Odd.monotone T ℓ).1,hs.trans (Odd.monotone T ℓ).2⟩⟩
end Stable
