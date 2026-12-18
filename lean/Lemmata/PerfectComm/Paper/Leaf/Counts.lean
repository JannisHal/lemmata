module

public import Lemmata.PerfectComm.Paper.Leaf.Rows

@[expose] public section

/-! Counting the paper's inequalities separately from the equations.
The root pays for the vertex signs, disjoint leaves pay for the scale,
and all other rows are equations. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper.Leaf
open Finset Classical StabGen StabGen.LP
open Lemmata.PerfectComm (digits Perfect inc bit)
open Lemmata.XCLowerBounds (stabPolytope)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {U R K S : Finset α}
  {A B : Finset α → Prop} {V : Tree α Unit} {m k : ℕ} {v : α}
  {T : Transcript α} {z : Values α}

omit [Fintype α] in
lemma vanish_size (R : Finset α) : (vanish R).card ≤ R.card := card_image_le

lemma rows_size (G : SimpleGraph α) (T : Transcript α) :
    (rows G T).card + (Fintype.card α+1) ≤ 2*(Fintype.card α+1)*T.nodes := by
  induction T with
  | done R v =>
    rw [Tree.nodes,mul_one,two_mul]
    apply Nat.add_le_add_right
    cases v <;> rw [rows]
    · exact (card_insert_le ..).trans (Nat.add_le_add_right ((vanish_size R).trans
        (card_le_univ _)) _)
    · exact (card_insert_le ..).trans (Nat.add_le_add_right ((vanish_size _).trans
        (card_le_univ _)) _)
  | ask b k D T ih =>
    rw [rows,Tree.nodes]
    exact node_size b _ (fun i => rows G (T i)) (fun i => (T i).nodes) ih

lemma signs_size (α : Type) [Fintype α] : (signs α).card ≤ Fintype.card α :=
  card_image_le.trans (card_univ.le)

lemma size (G : SimpleGraph α) (T : Transcript α) :
    (system G T).card + 1 ≤ 2*(Fintype.card α+1)*T.nodes := by
  have bound : (system G T).card ≤ Fintype.card α + (rows G T).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (signs_size _) _)
  have := rows_size G T
  omega

def disjointLeaves : Transcript α → ℕ
  | .done _ none => 1
  | .done _ (some _) => 0
  | .ask _ _ _ t => ∑ i, disjointLeaves (t i)

omit [Fintype α] in
lemma disjoint_leaves (T : Transcript α) : disjointLeaves T ≤ T.leaves := by
  induction T with
  | done U v => cases v <;> simp [disjointLeaves,Tree.leaves]
  | ask _ _ _ _ ih => exact sum_le_sum fun i _ => ih i

lemma count_rows (G : SimpleGraph α) (T : Transcript α) :
    (inequalities (rows G T)).card ≤ disjointLeaves T := by
  induction T with
  | done R v =>
    cases v with
    | none =>
      have sub : inequalities (apart R) ⊆ {(false,∅,{root none})} := by
        intro r hr
        obtain ⟨rm,le⟩ := mem_filter.mp hr
        rcases mem_insert.mp rm with e|h
        · exact mem_singleton.mpr e
        obtain ⟨x,_,rfl⟩ := mem_image.mp h
        contradiction
      exact (card_le_card sub).trans (card_singleton _).le
    | some v =>
      have nil : inequalities (found G v) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro r hr
        obtain ⟨rm,le⟩ := mem_filter.mp hr
        rcases mem_insert.mp rm with rfl|h
        · contradiction
        obtain ⟨x,_,rfl⟩ := mem_image.mp h
        contradiction
      rw [rows,nil,card_empty]
      exact Nat.zero_le _
  | ask b k D T ih =>
    rw [rows,disjointLeaves]
    exact (node_inequalities b _ (fun i => rows G (T i))).trans (sum_le_sum fun i _ => ih i)

theorem one_per_disjoint (G : SimpleGraph α) (T : Transcript α) :
    (inequalities (system G T)).card ≤ Fintype.card α + disjointLeaves T := by
  rw [inequalities,system,filter_union]
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_filter_le _ _).trans (signs_size α)) (count_rows G T))

omit [Fintype α] in
lemma vanish_root {r : Row α} {x : Col α}
    (h : r ∈ vanish R) (hx : x ∈ r.2.1 ∪ r.2.2) : x.1 = [] := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  simp only [union_empty,mem_singleton] at hx
  rw [hx]; rfl

lemma rows_covered (G : SimpleGraph α) (T : Transcript α)
    (r : Row α) (hr : r ∈ rows G T) (x : Col α) (hx : x ∈ r.2.1 ∪ r.2.2) :
    x.1 ∈ addresses T := by
  induction T generalizing x r with
  | done R v =>
    cases v
    · rw [rows,apart] at hr
      rcases mem_insert.mp hr with rfl|h
      · simp only [empty_union,mem_singleton] at hx
        rw [hx]; exact root_addr _
      rw [vanish_root h hx]; exact root_addr _
    · rw [rows,found] at hr
      rcases mem_insert.mp hr with rfl|h
      · rcases mem_union.mp hx with l|r
        · rw [mem_singleton.mp l]; exact root_addr _
        rw [mem_singleton.mp r]; exact root_addr _
      rw [vanish_root h hx]; exact root_addr _
  | ask b k D T ih =>
    rw [rows] at hr
    exact node_covered b D (fun _ => ∅) T (fun i => rows G (T i)) ih r hr x hx

lemma columns_size (G : SimpleGraph α) (T : Transcript α) :
    (columns (system G T)).card ≤ T.nodes*(Fintype.card α+1) := by
  apply columns_le T
  intro r hr x hx
  rcases mem_union.mp hr with h|h
  · obtain ⟨v,_,rfl⟩ := mem_image.mp h
    simp only [empty_union,mem_singleton] at hx
    rw [hx]; exact root_addr _
  exact rows_covered G T r h x hx

end Lemmata.PerfectComm.Paper.Leaf
