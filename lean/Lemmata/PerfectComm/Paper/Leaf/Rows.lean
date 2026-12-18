module

public import Lemmata.PerfectComm.Paper.Leaf.Mark

@[expose] public section

/-! The linear system with marks. At a Bob node the sum uses
the full vectors, including excluded coordinates. A match leaf has
only equations, so its scale is free to be negative. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper.Leaf
open Finset Classical StabGen StabGen.LP
open Lemmata.PerfectComm (digits Perfect inc bit)
open Lemmata.XCLowerBounds (stabPolytope)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {U R K S : Finset α}
  {A B : Finset α → Prop} {V : Tree α Unit} {m k : ℕ} {v : α}
  {T : Transcript α} {z : Values α}

def vanish (R : Finset α) : System α :=
  R.image fun x => (true,{root (some x)},∅)

def apart (R : Finset α) : System α :=
  insert (false,∅,{root none}) (vanish R)

def found (G : SimpleGraph α) (v : α) : System α :=
  insert (true,{root (some v)},{root none}) (vanish (univ.filter (G.Adj v)))

def rows (G : SimpleGraph α) : Transcript α → System α
  | .done R none => apart R
  | .done _ (some v) => found G v
  | .ask b k _ T => link b (fun _ : Fin k => ∅) ∪
      univ.biUnion (fun i : Fin k => (rows G (T i)).image (rename i.val))

def signs (α : Type) [Fintype α] : System α :=
  univ.image fun x : α => (false,∅,{root (some x)})

def system (G : SimpleGraph α) (T : Transcript α) : System α := signs α ∪ rows G T

omit [Fintype α] in
lemma apart_iff : Solves (apart R) z ↔
    0 ≤ z (root none) ∧ ∀ x ∈ R, z (root (some x)) = 0 := by
  simp only [apart,vanish,Solves,forall_mem_insert,forall_mem_image,Holds,
    Bool.false_eq_true,↓reduceIte,sum_empty,sum_singleton]

lemma found_iff : Solves (found G v) z ↔ z (root (some v)) = z (root none) ∧
    ∀ x, G.Adj v x → z (root (some x)) = 0 := by
  simp only [found,vanish,Solves,forall_mem_insert,forall_mem_image,Holds,
    ↓reduceIte,sum_empty,sum_singleton,mem_filter,mem_univ,true_and]

lemma system_iff : Solves (system G T) z ↔
    (∀ x, 0 ≤ z (root (some x))) ∧ Solves (rows G T) z := by
  rw [system,Solves,forall_mem_union]
  apply and_congr_left
  intro _
  simp only [signs,forall_mem_image,mem_univ,true_implies,Holds,Bool.false_eq_true,
    ↓reduceIte,sum_empty,sum_singleton]

lemma node_iff {b : Bool} {D : Fin k → Finset α} {t : Fin k → Transcript α} :
    Solves (rows G (.ask b k D t)) z ↔
      Solves (link b (fun _ : Fin k => ∅)) z ∧ ∀ i, Solves (rows G (t i)) (z ∘ child i.val) := by
  simp only [rows,Solves,forall_mem_union]
  apply and_congr_right
  intro _
  constructor
  · intro h i r hr
    exact (holds_rename ..).mp (h _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hr⟩))
  · intro h r hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact (holds_rename ..).mpr (h i s hs)

lemma add_iff : Solves (link false (fun _ : Fin k => (∅ : Finset α))) z ↔
    ∀ j, z (root j) = ∑ i : Fin k, z (child i.val (root j)) := by
  rw [sum_iff]
  simp only [notMem_empty]
  exact ⟨fun h j => by cases j; exact h.1; exact h.2 _, fun h => ⟨h none,fun x => h (some x)⟩⟩

/-- Only Alice's private messages are needed to bound a clique, even
when no stable set could have chosen the path to this node. -/
theorem Valid.upper (h : Valid A B T) (ok : Solves (rows G T) z)
    (ak : A K) (cl : G.IsClique (K : Set α)) :
    ∑ x ∈ K, z (root (some x)) ≤ z (root none) := by
  induction h generalizing z with
  | apart left _ =>
    obtain ⟨scale,marks⟩ := apart_iff.mp ok
    rw [sum_eq_zero (fun x hx => marks x (left K ak hx))]
    exact scale
  | @found A B v left _ =>
    obtain ⟨scale,zeros⟩ := found_iff.mp ok
    have vk := left K ak
    rw [sum_eq_single_of_mem v vk (fun x hx ne => zeros x (cl vk hx ne.symm)),scale]
  | alice I safe _ ih =>
    obtain ⟨i,hi⟩ := safe K ak
    obtain ⟨link,each⟩ := node_iff.mp ok
    simp_rw [copy_iff.mp link i]
    exact ih i (each i) ⟨ak,hi⟩
  | bob I safe _ ih =>
    obtain ⟨link,each⟩ := node_iff.mp ok
    simp_rw [add_iff.mp link]
    rw [sum_comm]
    exact sum_le_sum fun i _ => ih i (each i) ak

omit [Fintype α] in
lemma zero (Q : System α) : Solves Q 0 := by
  intro r _
  simp [Holds]

/-- Every equation at a leaf is local to that node. Inactive subtrees
get the zero assignment, including subtrees that Bob could never enter. -/
theorem Valid.lift (h : Valid A B T) (bs : B S) (st : G.IsIndepSet (S : Set α)) :
    ∃ z, Solves (rows G T) z ∧ ∀ j, z (root j) = incidence S 1 j := by
  induction h with
  | apart _ right =>
    refine ⟨fun c => incidence S 1 c.2,apart_iff.mpr ⟨zero_le_one,?_⟩,fun _ => rfl⟩
    intro x hx
    have out : x ∉ S := fun xs => disjoint_left.mp (right S bs) xs hx
    simp [root,incidence,inc,bit,out]
  | @found A B v _ right =>
    have vs := right S bs
    refine ⟨fun c => incidence S 1 c.2,found_iff.mpr ⟨?_,?_⟩,fun _ => rfl⟩
    · simp [root,incidence,inc,bit,vs]
    intro x hx
    have out : x ∉ S := fun xs => st vs xs hx.ne hx
    simp [root,incidence,inc,bit,out]
  | alice I _ _ ih =>
    choose Z sol val using fun i => ih i bs
    refine ⟨glue (incidence S 1) Z,node_iff.mpr ⟨copy_iff.mpr ?_,?_⟩,fun _ => rfl⟩
    · intro i j
      rw [glue_child,glue_root,val]
    intro i
    rw [glue_sub]
    exact sol i
  | @bob A B k T I safe _ ih =>
    obtain ⟨i,hi⟩ := safe S bs
    obtain ⟨u,sol,val⟩ := ih i ⟨bs,hi⟩
    let Z (j : Fin k) : Values α := if j = i then u else 0
    refine ⟨glue (incidence S 1) Z,node_iff.mpr ⟨add_iff.mpr ?_,?_⟩,fun _ => rfl⟩
    · intro j
      simp only [glue_root,glue_child]
      rw [sum_eq_single_of_mem i (mem_univ _) (fun x _ ne => by simp [Z,ne])]
      simp [Z,val]
    intro j
    rw [glue_sub]
    by_cases e : j = i
    · subst j
      simpa only [Z,↓reduceIte] using sol
    simp only [Z,e,↓reduceIte]
    exact zero _

theorem exact_projection (pg : Perfect G)
    (h : Valid (fun K => G.IsClique (K : Set α)) (fun S => G.IsIndepSet (S : Set α)) T) :
    LP.projection (system G T) = stabPolytope G := by
  apply Set.Subset.antisymm
  · rintro x ⟨z,sol,one,xz⟩
    obtain ⟨pos,rows⟩ := system_iff.mp sol
    apply mem_stab_of_cliques pg
    · intro v; rw [← xz]; exact pos _
    intro K cl
    simp_rw [← xz]
    exact (h.upper rows cl cl).trans_eq one
  · rw [← hull_eq_stab]
    apply convexHull_min _ (LP.convex _)
    rintro x ⟨S,st,rfl⟩
    obtain ⟨z,sol,val⟩ := h.lift st st
    refine ⟨z,system_iff.mpr ⟨?_,sol⟩,val none,fun v => (val (some v)).trans (one_mul _)⟩
    intro v
    rw [val,incidence,one_mul]
    exact Nat.cast_nonneg _

end Lemmata.PerfectComm.Paper.Leaf
