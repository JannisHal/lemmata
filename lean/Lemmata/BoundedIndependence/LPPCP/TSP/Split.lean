module

public import Lemmata.BoundedIndependence.LPPCP.TSP.Tour
public import Mathlib.Tactic.FinCases

/-! From directed arcs to a symmetric (1,2)-metric. Each vertex becomes three
cities in a path. On an arbitrary tour, only vertices incident to a length-two
edge can fail to have the intended directed behavior. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.TSP
variable {V : Type}

/-- The difficult subclass of strict metrics, including all the metric axioms. -/
structure Metric12 (V : Type) where
  d : V → V → ℝ
  diag : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  two : ∀ x y, x ≠ y → d x y = 1 ∨ d x y = 2

def length [Fintype V] (d : Metric12 V) (T : Tour V) : ℝ := ∑ x, d.d x (T.val x)

open Classical in
def ofGraph (G : V → V → Prop) (hg : ∀ x y, G x y ↔ G y x) : Metric12 V where
  d x y := if x = y then 0 else 1 + (penalty (G x y) : ℝ)
  diag _ := by simp
  pos _ _ h := by rw [ite_eq_right h]; positivity
  symm x y := by rw [hg x y]; simp only [eq_comm]
  triangle x y z := by
    by_cases h : x = y
    · subst y; simp
    by_cases h' : y = z
    · subst z; simp
    rw [ite_eq_right h,ite_eq_right h']
    unfold penalty; split_ifs <;> norm_num
  two x y h := by rw [ite_eq_right h]; unfold penalty; split <;> norm_num

lemma length_graph [Fintype V] (G : V → V → Prop) (hg : ∀ x y, G x y ↔ G y x)
    (T : Tour V) (hV : 3 ≤ Fintype.card V) :
    length (ofGraph G hg) T = Fintype.card V + (defects G T:ℝ) := by
  have hn (x) : x ≠ T.val x := by
    intro hx
    exact T.distinct hV x (hx.symm.trans ((Equiv.eq_symm_apply _).mpr hx.symm))
  simp [length, ofGraph,hn,sum_add_distrib,defects]

/-- An abstract partial traversal. The conditions concern only clean vertices;
a dirty vertex may have arbitrary incident arcs. -/
structure Routing (A : V → V → Prop) where
  bad : Finset V
  arc : V → V → Prop
  incoming : ∀ x, x ∉ bad → ∃ y, arc y x
  outgoing : ∀ x, x ∉ bad → ∃ y, arc x y
  left : ∀ {x y z}, x ∉ bad → arc y x → arc z x → y = z
  right : ∀ {x y z}, x ∉ bad → arc x y → arc x z → y = z
  in_ok : ∀ {x y}, x ∉ bad → arc y x → A y x
  out_ok : ∀ {x y}, x ∉ bad → arc x y → A x y
  no_pair : ∀ {x y}, x ∉ bad → y ∉ bad → arc x y → ¬arc y x

abbrev City (V : Type) := V × Fin 3

def cheap (A : V → V → Prop) : City V → City V → Prop
  | (x,0),(y,1) | (x,1),(y,2) => x = y
  | (x,1),(y,0) | (x,2),(y,1) => y = x
  | (x,2),(y,0) => A x y
  | (x,0),(y,2) => A y x
  | _,_ => False

lemma cheap_symm (A : V → V → Prop) (x y : City V) : cheap A x y ↔ cheap A y x := by
  rcases x with ⟨x,i⟩; rcases y with ⟨y,j⟩; fin_cases i <;> fin_cases j <;> rfl

def metric (A : V → V → Prop) := ofGraph (cheap A) (cheap_symm A)

variable [Fintype V]

lemma cities (hV : 3 ≤ Fintype.card V) : 3 ≤ Fintype.card (City V) := by
  simp [City]; omega

/-- Directed tours lift without changing the number of defects, simultaneously
for all choices of the cheap arcs. -/
theorem lift_tour (T : Tour V) : ∃ U : Tour (City V),
    (∀ x, U.val (x,0) = (x,1)) ∧ ∀ A : V → V → Prop, defects (cheap A) U = defects A T := by
  let f : City V → City V
    | (x,0) => (x,1)
    | (x,1) => (x,2)
    | (x,2) => (T.val x,0)
  have hs : Function.Surjective f := by
    rintro ⟨x,i⟩; fin_cases i
    · exact ⟨(T.val.symm x,2),by simp [f]⟩
    · exact ⟨(x,0),rfl⟩
    · exact ⟨(x,1),rfl⟩
  have hi (P : City V → Prop) (h : ∀ i, P i ↔ P (f i)) : ∀ i j, P i ↔ P j := by
    have he (x) : P (x,0) ↔ P (T.val x,0) := (h (x,0)).trans ((h (x,1)).trans (h (x,2)))
    have he' (x : V) (i : Fin 3) : P (x,0) ↔ P (x,i) := by
      fin_cases i
      · rfl
      · exact h (x,0)
      · exact (h (x,0)).trans (h (x,1))
    rintro ⟨x,i⟩ ⟨y,j⟩
    exact (he' x i).symm.trans ((T.same (fun z => P (z,0)) he x y).trans (he' y j))
  refine ⟨Tour.ofNext f hs hi,fun _ => rfl,fun A => ?_⟩
  change ∑ z, penalty (cheap A z (f z)) = _
  rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro x _
  rw [Fin.sum_univ_three]; simp [f,cheap]

namespace Split
variable (A : V → V → Prop) (T : Tour (City V))

open Classical in
def broken := univ.filter (fun z => ¬ cheap A z (T.val z))
open Classical in
def dirty : Finset V := (broken A T).image Prod.fst ∪ (broken A T).image (Prod.fst ∘ T.val)

lemma dirty_card : (dirty A T).card ≤ 2 * defects (cheap A) T := by
  classical
  have he : (broken A T).card = defects (cheap A) T := by
    rw [broken,card_filter]; apply sum_congr rfl; intro x _
    unfold penalty; split_ifs <;> simp_all
  rw [← he,two_mul]; exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

variable {A T} {x y : V}

lemma clean (hx : x ∉ dirty A T) {i : Fin 3} {z : City V} (he : Tour.Adj T (x,i) z) :
    cheap A (x,i) z := by
  classical
  rcases he with e|e
  · subst z; by_contra hn
    exact hx (mem_union_left _ (mem_image.mpr ⟨(x,i),mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩))
  · rw [cheap_symm,← e]; by_contra hn
    exact hx (mem_union_right _ (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hn⟩,by simp [e]⟩))

lemma middle (hV : 3 ≤ Fintype.card V) (hx : x ∉ dirty A T) :
    Tour.Adj T (x,0) (x,1) ∧ Tour.Adj T (x,2) (x,1) := by
  have h := T.force (cities hV) (x,1) (x,0) (x,2) (by
    rintro ⟨y,i⟩ hi
    have he := clean hx hi
    fin_cases i <;> simp [cheap] at he ⊢ <;> grind)
  exact ⟨h.1.rev,h.2.rev⟩

private lemma other {a b : City V} (hV : 3 ≤ Fintype.card V) (T : Tour (City V)) :
    ∃ z, Tour.Adj T a z ∧ z ≠ b := by
  by_cases h : T.val a = b
  · exact ⟨T.val.symm a,.inr (T.val.apply_symm_apply a),by rw [← h]; exact (T.distinct (cities hV) a).symm⟩
  · exact ⟨_,.inl rfl,h⟩

def link (T : Tour (City V)) (x y : V) := Tour.Adj T (x,2) (y,0)

lemma entering (hV : 3 ≤ Fintype.card V) (hx : x ∉ dirty A T) : ∃ y, link T y x := by
  obtain ⟨⟨y,i⟩,he,hne⟩ := other (a := (x,0)) (b := (x,1)) hV T
  have h := clean hx he
  fin_cases i
  · exact h.elim
  · exact (hne (Prod.ext (by exact h.symm) rfl)).elim
  · exact ⟨y,he.rev⟩

lemma leaving (hV : 3 ≤ Fintype.card V) (hx : x ∉ dirty A T) : ∃ y, link T x y := by
  obtain ⟨⟨y,i⟩,he,hne⟩ := other (a := (x,2)) (b := (x,1)) hV T
  have h := clean hx he
  fin_cases i
  · exact ⟨y,he⟩
  · exact (hne (Prod.ext (by exact h) rfl)).elim
  · exact h.elim

/-- Reciprocal links would close a subtour on at most six cities. -/
lemma no_pair (hV : 3 ≤ Fintype.card V) (hx : x ∉ dirty A T) (hy : y ∉ dirty A T)
    (hxy : link T x y) (hyx : link T y x) : False := by
  classical
  have h (u v : V) (hu : u ∉ dirty A T) (huv : link T u v) (hvu : link T v u) (i : Fin 3) :
      (T.val (u,i)).1 = u ∨ (T.val (u,i)).1 = v := by
    obtain ⟨hi,ho⟩ := middle hV hu
    have hn : Tour.Adj T (u,i) (T.val (u,i)) := .inl rfl
    fin_cases i
    · exact (hi.two (Tour.Adj.rev hvu) (by simp) hn).imp (congrArg Prod.fst) (congrArg Prod.fst)
    · left; rcases hi.rev.two ho.rev (by simp) hn with he|he <;> exact congrArg Prod.fst he
    · exact (ho.two huv (by simp) hn).imp (congrArg Prod.fst) (congrArg Prod.fst)
  let P := fun z : City V => z.1 = x ∨ z.1 = y
  have hp : ∀ z, P z → P (T.val z) := by
    rintro ⟨u,i⟩ (hu|hu) <;> dsimp at hu <;> subst u
    · exact h x y hx hxy hyx i
    · exact (h y x hy hyx hxy i).symm
  have hs : (univ : Finset V) ⊆ {x,y} := by
    intro z _; simpa [P] using T.all P hp (x,0) (z,0) (.inl rfl)
  have hc := (card_le_card hs).trans (card_insert_le ..)
  rw [card_univ,card_singleton] at hc; omega

/-- Project any symmetric tour. A defect can spoil at most two directed vertices. -/
theorem project (A : V → V → Prop) (T : Tour (City V)) (hV : 3 ≤ Fintype.card V) :
    ∃ R : Routing A, R.bad.card ≤ 2 * defects (cheap A) T := by
  refine ⟨⟨dirty A T,link T,fun _ => entering hV,fun _ => leaving hV,?_,?_,
    fun hx he => clean hx (Tour.Adj.rev he), fun hx he => clean hx he,
    fun hx hy hxy hyx => no_pair hV hx hy hxy hyx⟩,dirty_card A T⟩
  · intro x y z hx hy hz
    have h := (middle hV hx).1.two (Tour.Adj.rev hy) (by simp) (Tour.Adj.rev hz)
    simpa [eq_comm] using h
  · intro x y z hx hy hz
    have h := (middle hV hx).2.two hy (by simp) hz
    simpa [eq_comm] using h
end Split
end LPPCP.TSP
