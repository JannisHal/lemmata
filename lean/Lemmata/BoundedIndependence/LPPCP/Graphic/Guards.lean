module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Accounting

/-! Turn an arbitrary long-cycle guard permutation into a single cycle.
Only one outgoing link per original orbit is ever charged. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Equiv
open scoped Classical
namespace LPPCP.Graphic.Guards
variable {J : Type} [Fintype J] (p : Perm J)

def orbit (j : J) := univ.filter (p.SameCycle j)

def root (j : J) := (Quotient.mk (Perm.SameCycle.setoid p) j).out

omit [Fintype J] in
lemma conn (j : J) : p.SameCycle j (root p j) :=
  Perm.SameCycle.symm (Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid p) j)))

omit [Fintype J] in
lemma shared {i j : J} (h : p.SameCycle i j) : root p i = root p j :=
  congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid p) h)

def roots := univ.image (root p)

lemma fixed {j} (h : j ∈ roots p) : root p j = j := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact (shared p (conn p i)).symm

lemma contains (j : J) : root p j ∈ roots p := mem_image_of_mem _ (mem_univ _)

lemma bill {g : ℕ} (h : ∀ j, g ≤ (orbit p j).card) : (roots p).card*g ≤ Fintype.card J := by
  have hu : (↑(roots p) : Set J).PairwiseDisjoint (orbit p) := by
    intro i hi j hj hn; apply disjoint_left.mpr; intro t ht ht'
    have he := shared p (((mem_filter.mp ht).2).trans (mem_filter.mp ht').2.symm)
    exact hn ((fixed p hi).symm.trans (he.trans (fixed p hj)))
  have he := card_le_univ ((roots p).biUnion (orbit p))
  rw [card_biUnion hu] at he
  simpa using (sum_le_sum (s := roots p) (fun i _ => h i)).trans he

lemma propagate (Q : J → Prop) (h : ∀ i, i ∉ roots p → (Q i ↔ Q (p i))) (i : J) :
    Q i ↔ Q (root p i) := by
  obtain ⟨n,hn⟩ := (conn p i).exists_nat_pow_eq
  induction n generalizing i with
  | zero => change i = root p i at hn; exact iff_of_eq (congrArg Q hn)
  | succ n ih =>
    by_cases hi : i ∈ roots p
    · rw [fixed p hi]
    have he : root p (p i) = root p i := shared p Perm.SameCycle.rfl.apply_left
    rw [pow_succ,Perm.mul_apply] at hn
    exact (h i hi).trans ((ih (p i) (hn.trans he.symm)).trans (iff_of_eq (congrArg Q he)))

/-- The order differs from `p` only at one representative per cycle. -/
theorem join {g : ℕ} (h : ∀ j, g ≤ (orbit p j).card) :
    ∃ (t : TSP.Tour J) (U : Finset J), U.card*g ≤ Fintype.card J ∧ ∀ j, j ∉ U → t.val j = p j := by
  let T := TSP.Tour.someTour ↥(roots p)
  let f (i : J) := if hi : i ∈ roots p then p (T.val ⟨i,hi⟩) else p i
  have on (i : ↥(roots p)) : f i = p (T.val i) := by simp [f,i.property]
  have off (i) (hi : i ∉ roots p) : f i = p i := by simp [f,hi]
  have sur : Function.Surjective f := by
    intro y; obtain ⟨i,rfl⟩ := p.surjective y
    by_cases hi : i ∈ roots p
    · obtain ⟨t,ht⟩ := T.val.surjective ⟨i,hi⟩
      exact ⟨t,by rw [on,ht]⟩
    · exact ⟨_,off i hi⟩
  refine ⟨TSP.Tour.ofNext f sur ?_,roots p,bill p h,off⟩
  intro Q hQ i j
  have hh := propagate p Q (fun k hk => by rw [← off k hk]; exact hQ _)
  have same (k : ↥(roots p)) : Q k ↔ Q (T.val k) := by
    rw [hQ k,on,hh (p (T.val k)),shared p (Perm.SameCycle.rfl.apply_left (x := (T.val k).val)),
      fixed p (T.val k).property]
  exact (hh i).trans ((T.same (fun k => Q k) same ⟨_,contains p i⟩ ⟨_,contains p j⟩).trans (hh j).symm)
end LPPCP.Graphic.Guards
