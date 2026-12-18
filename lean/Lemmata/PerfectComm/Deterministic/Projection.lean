module

public import Lemmata.PerfectComm.Deterministic.Rows
public import Lemmata.PerfectComm.Bridge

@[expose] public section

/-! Exactness of the sparse system. At a copy node a clique chooses
one branch. At a sum node each restricted clique is tested in its
child. An independent set does the reverse when we lift its incidence
vector. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.LP
open Finset Classical Lemmata.PerfectComm
open Lemmata.XCLowerBounds (stabPolytope)

variable {α : Type} [Fintype α] {G : SimpleGraph α} {U K S : Finset α}
  {T : Tree α Unit} {m k : ℕ} {P : Finset α → Unit → Prop} {z : Values α}

def Good (G : SimpleGraph α) (U : Finset α) (z : Values α) :=
  (∀ x ∈ U, 0 ≤ z (root (some x))) ∧
  ∀ K ⊆ U, G.IsClique (K : Set α) → ∑ x ∈ K, z (root (some x)) ≤ z (root none)

omit [Fintype α] in
theorem copy_good {D : Fin k → Finset α} (avoid : Avoid G true D)
    (copy : ∀ (i : Fin k) (j : Option α), z (root j) = z (child i.val (root j)))
    (ih : ∀ i, Good G (U \ D i) (z ∘ child i.val)) : Good G U z := by
  constructor
  · intro x hx
    have cl : (Weighted.color G true).IsClique (({x} : Finset α) : Set α) := by
      intro i hi j hj ne
      exact False.elim (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm))
    obtain ⟨i,dis⟩ := avoid _ cl
    rw [copy i]
    exact (ih i).1 x (mem_sdiff.mpr ⟨hx,disjoint_left.mp dis (mem_singleton_self _)⟩)
  · intro K sub cl
    obtain ⟨i,dis⟩ := avoid K cl
    simp_rw [copy i]
    exact (ih i).2 K (fun x hx => mem_sdiff.mpr ⟨sub hx,disjoint_left.mp dis hx⟩) cl

omit [Fintype α] in
theorem sum_good {D : Fin k → Finset α}
    (scale : z (root none) = ∑ i : Fin k, z (child i.val (root none)))
    (coord : ∀ v : α, z (root (some v)) =
       ∑ i : Fin k, if v ∉ D i then z (child i.val (root (some v))) else 0)
    (ih : ∀ i, Good G (U \ D i) (z ∘ child i.val)) : Good G U z := by
  constructor
  · intro x hx
    rw [coord]
    apply sum_nonneg
    intro i _
    split
    next keep => exact (ih i).1 x (mem_sdiff.mpr ⟨hx,keep⟩)
    next => exact le_rfl
  · intro K sub cl
    simp_rw [coord]
    rw [sum_comm,scale]
    apply sum_le_sum
    intro i _
    rw [← sum_filter]
    apply (ih i).2
    · exact fun _ hx => mem_sdiff.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    · exact fun _ hx _ hy ne => cl (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne

theorem upper (h : Checked G U m T P)
    (endCl : ∀ V v, P V v → G.IsClique (V : Set α))
    (ok : Solves (compile T) z) : Good G U z := by
  induction h generalizing z with
  | @done V v P m hp =>
    obtain ⟨bound,pos⟩ := terminal_iff.mp ok
    refine ⟨pos,fun K sub _ => ?_⟩
    exact (sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => pos x hx)).trans bound
  | @ask V P f k a b c D T pos len bd safe _ ih =>
    obtain ⟨links,each⟩ := asks.mp ok
    have good (i : Fin k) := ih i endCl (each i)
    cases f
    · exact sum_good (sum_iff.mp links).1 (sum_iff.mp links).2 good
    · exact copy_good safe (copy_iff.mp links) good

def incidence (S : Finset α) (r : ℝ) : Option α → ℝ
  | none => r
  | some v => r * inc S v

omit [Fintype α] in
theorem stable_clique (st : G.IsIndepSet (S : Set α)) :
    Gᶜ.IsClique (S : Set α) :=
  fun _ hx _ hy ne => (G.compl_adj ..).mpr ⟨ne,st hx hy ne⟩

theorem lift (h : Checked G U m T P)
    (endCl : ∀ V v, P V v → G.IsClique (V : Set α))
    (st : G.IsIndepSet (S : Set α)) {r : ℝ} (pr : 0 ≤ r) :
    ∃ z, Solves (compile T) z ∧ ∀ j, z (root j) = incidence S r j := by
  induction h generalizing r with
  | @done V v P m hp =>
    refine ⟨fun c => incidence S r c.2,terminal_iff.mpr ⟨?_,?_⟩,fun _ => rfl⟩
    · change ∑ x ∈ V, r * inc S x ≤ r
      rw [← mul_sum]
      apply mul_le_of_le_one_right pr
      have total := inc_sum (endCl V v hp) st
      split at total <;> linarith
    · intro x _
      exact mul_nonneg pr (Nat.cast_nonneg _)
  | @ask V P f k a b c D T pos len bd safe _ ih =>
    cases f
    · obtain ⟨i,dis⟩ := safe S (stable_clique st)
      let share (j : Fin k) := if j = i then r else 0
      have nn (j) : 0 ≤ share j := by unfold share; split <;> first | exact pr | exact le_rfl
      choose Z solved vals using fun j => ih j endCl (nn j)
      refine ⟨glue (incidence S r) Z,asks.mpr ⟨sum_iff.mpr ⟨?_,?_⟩,?_⟩,fun _ => rfl⟩
      · simp only [glue_root,glue_child,vals,incidence,share]
        simp
      · intro x
        simp only [glue_root,glue_child,vals,incidence,share]
        rw [sum_eq_single i]
        · by_cases hx : x ∈ S
          · have hnot := disjoint_left.mp dis hx
            simp [hnot]
          · simp [inc,bit,hx]
        · intro j _ ne; simp [ne]
        · simp
      · intro j; rw [glue_sub]; exact solved j
    · choose Z solved vals using fun i => ih i endCl pr
      refine ⟨glue (incidence S r) Z,asks.mpr ⟨copy_iff.mpr ?_,?_⟩,fun _ => rfl⟩
      · exact fun i j => by rw [glue_child,vals,glue_root]
      · intro j; rw [glue_sub]; exact solved j

def projection (Q : System α) : Set (α → ℝ) :=
  {x | ∃ z : Values α, Solves Q z ∧ z (root none) = 1 ∧ ∀ v, z (root (some v)) = x v}

omit [Fintype α] in
theorem convex (Q : System α) : Convex ℝ (projection Q) := by
  rintro x ⟨z,sol,one,xz⟩ y ⟨w,ok,unit,yw⟩ a b pa pb eq
  refine ⟨a • z + b • w,?_,?_,?_⟩
  · intro r hr
    have l := sol r hr
    have s := ok r hr
    simp only [Holds,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum] at l s ⊢
    by_cases h : r.1 = true <;> simp only [h,↓reduceIte] at l s ⊢
    · rw [l,s]
    · exact add_le_add (mul_le_mul_of_nonneg_left l pa) (mul_le_mul_of_nonneg_left s pb)
  · simp [one,unit,eq]
  · intro v; simp [xz,yw]

theorem exact_projection (pg : Perfect G) (h : Checked G univ m T (Finish.End G)) :
    projection (compile T) = stabPolytope G := by
  apply Set.Subset.antisymm
  · rintro x ⟨z,sol,one,xz⟩
    have good := upper h (fun _ _ => id) sol
    apply mem_stab_of_cliques pg
    · intro v; rw [← xz]; exact good.1 v (mem_univ _)
    · intro K cl
      simp_rw [← xz]
      exact (good.2 K (subset_univ _) cl).trans_eq one
  · rw [← hull_eq_stab]
    apply convexHull_min _ (convex _)
    rintro x ⟨S,st,rfl⟩
    obtain ⟨z,ok,val⟩ := lift h (fun _ _ => id) st (zero_le_one : (0:ℝ) ≤ 1)
    exact ⟨z,ok,val none,fun v => (val (some v)).trans (one_mul _)⟩

end Lemmata.PerfectComm.StabGen.LP
