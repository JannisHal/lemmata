module

public import Lemmata.TspBounds.Weighted.Layers
public import Lemmata.TspBounds.Weighted.Conditional

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A description gives two free row colours, all chain readings and
the two hub-to-leaf readings per block. The third colour is the XOR.
Every even reading is included in the weighted sum. -/
noncomputable section
namespace TspWeighted
open Finset TspCount
open FixedHost.Rank (Cube)
open scoped BigOperators
variable {l n : ℕ}

def evenRow (x y : Word l n) (c : Color) : Word l n :=
  match c.val with | 0 => x | 1 => y | _ => plus x y

def slotBits (w : Wiring l n) (x y : Word l n) (b : Block l n) (q : Phase) :=
  evenRow x y b.1.1 (site w (b,q))

def readings (w : Wiring l n) (x y : Word l n) (u : Cube (Root l n)) (g : Cube (Leaf l n))
    (j : Switch l n) : Reading :=
  if j.2 = 0 then (u (root j.1 false),g (j.1,false),u (root j.1 true),g (j.1,true))
  else
    let a := decide (j.2 = 2)
    leafReading (g (j.1,a)) (sideBits (slotBits w x y j.1) a)

lemma read_leaf (w : Wiring l n) (x y : Word l n) (u g) (b : Block l n) (a : Bool) :
    readings w x y u g (b,leaf a) = leafReading (g (b,a)) (sideBits (slotBits w x y b) a) := by
  cases a <;> rfl

def score (t : Twists l n) (r : Switch l n → Reading) :=
  ∑ j, toll (decide (j.2 = 0)) (t j) (r j)

def terms (t : Twists l n) (r : Switch l n → Reading) :=
  ∏ j, term (decide (j.2 = 0)) (t j) (r j)

def Z (w : Wiring l n) (t : Twists l n) :=
  ∑ x, ∑ y, ∑ u, ∑ g, terms t (readings w x y u g)

lemma terms_nn (t : Twists l n) (r) : 0 ≤ terms t r :=
  prod_nonneg fun _ _ => term_nn _ _ _

lemma Z_nn (w : Wiring l n) (t) : 0 ≤ Z w t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => terms_nn _ _

theorem included (w : Wiring l n) (t : Twists l n) (x y : Word l n) (u g)
    (h : ∀ j, valid (readings w x y u g j)) :
    z^score t (readings w x y u g) ≤ Z w t := by
  let f a b i k := terms t (readings w a b i k)
  have he : z^score t (readings w x y u g) = f x y u g := by
    simp only [f,terms,term,h,ite_true,score,← prod_pow_eq_pow_sum]
  have nn (a b i k) : 0 ≤ f a b i k := terms_nn _ _
  rw [he]
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ b, ∑ i, ∑ k, f a b i k)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _ _)
    (mem_univ x))
  refine le_trans ?_ (single_le_sum (f := fun b => ∑ i, ∑ k, f x b i k)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _ _) (mem_univ y))
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ k, f x y i k)
    (fun _ _ => sum_nonneg fun _ _ => nn _ _ _ _) (mem_univ u))
  exact single_le_sum (f := f x y u) (fun _ _ => nn _ _ _ _) (mem_univ g)

lemma sum_terms (r : Switch l n → Reading) :
    (∑ t, terms t r) = ∏ j, mass (decide (j.2 = 0)) (r j) :=
  by
    unfold terms mass
    rw [Fintype.prod_sum]

lemma block_terms (w : Wiring l n) (x y : Word l n) (u g) (b : Block l n) :
    (∏ j : Fin 3, mass (decide (j = 0)) (readings w x y u g (b,j))) =
      raw (u (root b false)) (u (root b true)) (slotBits w x y b) (fun a => g (b,a)) := by
  rw [Fin.prod_univ_three,raw,Fintype.prod_bool,mul_assoc,mul_comm
    (mass false (leafReading (g (b,true)) (sideBits (slotBits w x y b) true)))]
  rfl

lemma sum_links (w : Wiring l n) (x y : Word l n) (u : Cube (Root l n)) :
    (∑ g, ∑ t, terms t (readings w x y u g)) =
      ∏ b, weight (u (root b false)) (u (root b true)) (slotBits w x y b) := by
  simp_rw [sum_terms]
  refine Eq.trans ?_ (split_sum (I := Block l n) (J := Bool)
    (fun b => raw (u (root b false)) (u (root b true)) (slotBits w x y b)))
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun b _ => block_terms _ _ _ _ _ _

lemma sum_chains (w : Wiring l n) (x y : Word l n) :
    (∑ u, ∑ g, ∑ t, terms t (readings w x y u g)) =
      ∏ c, colorMass c (scatter (w c) (evenRow x y c)) := by
  let f (v : Name n) (u : Cube (Fin (l+1))) :=
    ∏ j : Fin l, weight (u j.castSucc) (u j.succ) (slotBits w x y (v,j))
  calc
    _ = ∑ u : Cube (Root l n), ∏ v, f v (fun j => u (v,j)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_links,Fintype.prod_prod_type]
      rfl
    _ = ∏ v, ∑ u, f v u := split_sum f
    _ = _ := by rw [Fintype.prod_prod_type]; rfl

theorem sum_Z (w : Wiring l n) :
    (∑ t, Z w t) = ∑ x, ∑ y, ∏ c, colorMass c (scatter (w c) (evenRow x y c)) := by
  rw [Z_sum_aux]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_chains _ _ _
where
  Z_sum_aux : (∑ t, Z w t) = ∑ x, ∑ y, ∑ u, ∑ g, ∑ t, terms t (readings w x y u g) := by
    unfold Z
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

end TspWeighted
