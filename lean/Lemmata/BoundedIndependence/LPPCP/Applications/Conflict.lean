module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Parity
public import Lemmata.BoundedIndependence.LPPCP.Quadratic
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Optimization
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-! Objective-independent conflict graphs. All eight local words are present,
including rejecting and inconsistent words. Only the binary prices vary. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Conflict
variable {X J V : Type} [Fintype J]

structure Host (X J V : Type) where
  addr : J → Fin 3 → V
  fail : X → J → Cube 3 → Bool

abbrev Vertex (J : Type) := J × Cube 3

namespace Host
variable (D : Host X J V)

def view (y : V → Bool) (j : J) : Cube 3 := y ∘ D.addr j

def bad (x : X) (y : V → Bool) :=
  (∑ j, val (D.fail x j (D.view y j))) / (Fintype.card J : ℝ)

def graph : SimpleGraph (Vertex J) where
  Adj a b := a ≠ b ∧ (a.1 = b.1 ∨ ∃ i j, D.addr a.1 i = D.addr b.1 j ∧ a.2 i ≠ b.2 j)
  symm := ⟨by
    rintro a b ⟨h,he|⟨i,j,hi,hb⟩⟩
    · exact ⟨h.symm,.inl he.symm⟩
    · exact ⟨h.symm,.inr ⟨j,i,hi.symm,hb.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def price (x : X) (a : Vertex J) :=
  if ∃ y, D.view y a.1 = a.2 then 1 - val (D.fail x a.1 a.2) else 0

omit [Fintype J] in
lemma binary (x : X) (a : Vertex J) : D.price x a = 0 ∨ D.price x a = 1 := by
  unfold price; split
  · cases D.fail x a.1 a.2 <;> norm_num [val]
  · exact .inl rfl

lemma vertices : Fintype.card (Vertex J) = 8*Fintype.card J := by
  simp [Vertex,Cube,mul_comm]

lemma total_le (x : X) : (∑ a, D.price x a) ≤ 8*(Fintype.card J:ℝ) := by
  have h : (∑ a, D.price x a) ≤ ∑ _ : Vertex J, (1:ℝ) := by
    apply sum_le_sum; intro a _; rcases D.binary x a with h|h <;> simp [h]
  simpa [mul_comm] using h

abbrev Stable := {I : Finset (Vertex J) // D.graph.IsIndepSet (I : Set (Vertex J))}
abbrev Clique := {I : Finset (Vertex J) // D.graphᶜ.IsClique (I : Set (Vertex J))}
abbrev Cover := {I : Finset (Vertex J) // D.graph.IsVertexCover (I : Set (Vertex J))}

def points (y : V → Bool) : J ↪ Vertex J := ⟨fun j => (j,D.view y j),fun _ _ h => congrArg Prod.fst h⟩

def encode (y : V → Bool) : D.Stable := by
  refine ⟨univ.map (D.points y),?_⟩
  intro a ha b hb hn he
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := mem_map.mp hb
  rcases he.2 with h|⟨u,v,h,h'⟩
  · exact hn (congrArg (D.points y) h)
  · exact h' (congrArg y h)

def profit (x : X) (I : Finset (Vertex J)) := ∑ a ∈ I, D.price x a

lemma exact [Nonempty J] (x : X) (y : V → Bool) :
    D.profit x (D.encode y).val = (Fintype.card J:ℝ)*(1-D.bad x y) := by
  have h (j : J) : D.price x (D.points y j) = 1 - val (D.fail x j (D.view y j)) := by
    unfold price; rw [ite_eq_left (show ∃ z, D.view z (D.points y j).1 = (D.points y j).2 from ⟨y,rfl⟩)]; rfl
  simp only [profit,encode,sum_map,h,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,bad]
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]

omit [Fintype J] in
/-- Extend the realizable words of a stable set simultaneously. -/
lemma extend (I : D.Stable) : ∃ y : V → Bool, ∀ a ∈ I.val,
    (∃ z, D.view z a.1 = a.2) → D.view y a.1 = a.2 := by
  let y := fun v => decide (∃ b ∈ I.val, (∃ z, D.view z b.1 = b.2) ∧
    ∃ j, D.addr b.1 j = v ∧ b.2 j = true)
  refine ⟨y,?_⟩
  intro a ha hr; funext i; apply Bool.eq_iff_iff.mpr
  change y (D.addr a.1 i) = true ↔ _
  unfold y; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb,_,j,he,hj⟩
    by_cases h : a = b
    · subst b; obtain ⟨z,hz⟩ := hr
      rw [← hz] at hj ⊢; exact (congrArg z he.symm).trans hj
    · by_contra hn
      exact I.property ha hb h ⟨h,.inr ⟨i,j,he.symm,fun heq => hn (heq.trans hj)⟩⟩
  · exact fun h => ⟨a,ha,hr,i,rfl,h⟩

lemma dominates (I : D.Stable) : ∃ y, ∀ x, D.profit x I.val ≤ D.profit x (D.encode y).val := by
  obtain ⟨y,h⟩ := D.extend I
  refine ⟨y,fun x => ?_⟩
  have he : D.profit x I.val = ∑ a ∈ I.val ∩ (D.encode y).val, D.price x a := by
    symm; apply sum_subset inter_subset_left
    intro a ha hn; unfold price; apply ite_eq_right; intro hr
    exact hn (mem_inter.mpr ⟨ha,mem_map.mpr ⟨a.1,mem_univ _,Prod.ext rfl (h a ha hr)⟩⟩)
  rw [he]; apply sum_le_sum_of_subset_of_nonneg inter_subset_right
  intro a _ _; rcases D.binary x a with h|h <;> simp [h]

def toClique (I : D.Stable) : D.Clique := ⟨I.val,D.graph.isClique_compl.mpr I.property⟩
def toCover (I : D.Stable) : D.Cover := ⟨I.valᶜ,by rw [coe_compl,SimpleGraph.isVertexCover_compl]; exact I.property⟩

def maxSlack (c : ℝ) (x : X) (I : Finset (Vertex J)) :=
  (Fintype.card J:ℝ)*(1-c) - D.profit x I

def minSlack (c : ℝ) (x : X) (I : Finset (Vertex J)) :=
  D.profit x I - ((∑ a, D.price x a) - (Fintype.card J:ℝ)*(1-c))

lemma complement (x : X) (c : ℝ) (I : Finset (Vertex J)) :
    D.minSlack c x Iᶜ = D.maxSlack c x I := by
  unfold minSlack maxSlack profit; linarith [sum_add_sum_compl I (D.price x)]

variable [Nonempty J] {s c L : ℝ}

lemma bound (hs : ∀ x y, s ≤ D.bad x y) (x : X) (I : D.Stable) :
    D.profit x I.val ≤ (Fintype.card J:ℝ)*(1-s) := by
  obtain ⟨y,hy⟩ := D.dominates I; apply (hy x).trans
  rw [D.exact]; exact mul_le_mul_of_nonneg_left (by linarith [hs x y]) (by positivity)

/-- A common factor works in both directions. The integer 8 bounds the
number of local words, not the degree of the conflict graph. -/
theorem sound (hs : ∀ x y, s ≤ D.bad x y) (hc : 0 ≤ c) (hcs : c ≤ s) (hs' : s ≤ 1) (x : X) :
    let α := 1+(s-c)/8
    (∀ I : D.Stable, α*D.profit x I.val ≤ (Fintype.card J:ℝ)*(1-c)) ∧
    (∀ I : D.Clique, α*D.profit x I.val ≤ (Fintype.card J:ℝ)*(1-c)) ∧
    (∀ I : D.Cover, α*((∑ a, D.price x a) - (Fintype.card J:ℝ)*(1-c)) ≤ D.profit x I.val) := by
  intro α
  have hm : 0 ≤ (Fintype.card J : ℝ) := by positivity
  have ha : 0 ≤ α := by unfold α; linarith
  have hb (I : D.Stable) : α*D.profit x I.val ≤ (Fintype.card J:ℝ)*(1-c) := by
    apply (mul_le_mul_of_nonneg_left (D.bound hs x I) ha).trans
    have h : α*(1-s) ≤ 1-c := by unfold α; nlinarith [mul_nonneg (sub_nonneg.mpr hcs) (hc.trans hcs)]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h hm
  refine ⟨hb,fun I => hb ⟨I.val,D.graph.isClique_compl.mp I.property⟩,?_⟩
  intro I
  let J' : D.Stable := ⟨I.valᶜ,by rw [coe_compl,SimpleGraph.isIndepSet_compl_iff_isVertexCover]; exact I.property⟩
  have hh := D.bound hs x J'
  have he : D.profit x I.val + D.profit x J'.val = ∑ a, D.price x a := sum_add_sum_compl I.val _
  have hle : (∑ a, D.price x a) - (Fintype.card J:ℝ)*(1-c) ≤ 8*Fintype.card J :=
    (sub_le_self _ (mul_nonneg hm (by linarith))).trans (D.total_le x)
  unfold α; linarith only [he,hh,mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hcs)]

def Hard (c L : ℝ) :=
  Requires (fun x (I : D.Stable) => D.maxSlack c x I.val) L ∧
  Requires (fun x (I : D.Clique) => D.maxSlack c x I.val) L ∧
  Requires (fun x (I : D.Cover) => D.minSlack c x I.val) L

theorem transfer (h : Requires (fun x y => D.bad x y - c) L) : D.Hard c L := by
  have he (x : X) (y : V → Bool) : D.maxSlack c x (D.encode y).val = (Fintype.card J:ℝ)*(D.bad x y-c) := by
    rw [maxSlack,D.exact]; ring
  refine ⟨Bases.RS.rescale h D.encode (by positivity : 0 < (Fintype.card J:ℝ)) he,
    Bases.RS.rescale h (D.toClique ∘ D.encode) (by positivity : 0 < (Fintype.card J:ℝ)) he,
    Bases.RS.rescale h (D.toCover ∘ D.encode) (by positivity : 0 < (Fintype.card J:ℝ)) ?_⟩
  intro x y; exact (D.complement x c _).trans (he x y)
end Host
end LPPCP.Conflict
