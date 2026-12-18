module

public import Lemmata.PerfectComm.Deterministic.Extension

@[expose] public section

/-! Rows, inequalities and columns of the emitted system. One more
equation fixes the scale. The terminal signs cost at most n+1
inequalities per leaf. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.LP
open Finset Classical Lemmata.PerfectComm.Iterated

variable {α : Type} [Fintype α] {k : ℕ}

theorem terminal_size (U : Finset α) : (terminal U).card ≤ Fintype.card α+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (card_le_univ U)) _)

theorem links_size (b : Bool) (D : Fin k → Finset α) :
    (link b D).card ≤ (k+1)*(Fintype.card α+1) := by
  cases b
  · rw [link,ite_eq_right (by decide : false ≠ true)]
    exact card_image_le.trans (by simp)
  · rw [link,ite_eq_left rfl]
    exact card_image_le.trans (by simp)

theorem link_eq (b : Bool) (D : Fin k → Finset α) (r) (hr : r ∈ link b D) : r.1 = true := by
  unfold link at hr
  split at hr <;> obtain ⟨_,_,rfl⟩ := mem_image.mp hr <;> rfl

/-- The accounting at an internal node is independent of the leaf convention. -/
theorem node_size (b : Bool) (D : Fin k → Finset α) (Q : Fin k → System α) (m : Fin k → ℕ)
    (ih : ∀ i, (Q i).card + (Fintype.card α+1) ≤ 2*(Fintype.card α+1)*m i) :
    (link b D ∪ univ.biUnion (fun i : Fin k => (Q i).image (rename i.val))).card +
      (Fintype.card α+1) ≤ 2*(Fintype.card α+1)*(1 + ∑ i, m i) := by
  let n := Fintype.card α+1
  have bd (i : Fin k) : ((Q i).image (rename i.val)).card + n ≤
      2*n*m i :=
    (Nat.add_le_add_right card_image_le _).trans (ih i)
  have h := sum_le_sum (s:=univ) (fun i _ => bd i)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  apply (Nat.add_le_add_right (card_union_le ..) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add (links_size ..) card_biUnion_le) _).trans
  unfold n at h
  linarith only [h]

theorem size (T : Tree α Unit) :
    (compile T).card + (Fintype.card α+1) ≤ 2*(Fintype.card α+1)*T.nodes := by
  induction T with
  | done U v =>
    rw [compile,Tree.nodes,mul_one,two_mul]
    exact Nat.add_le_add_right (terminal_size _) _
  | ask b k D T ih =>
    rw [compile,Tree.nodes]
    exact node_size b D (fun i => compile (T i)) (fun i => (T i).nodes) ih

theorem node_inequalities (b : Bool) (D : Fin k → Finset α) (Q : Fin k → System α) :
    (inequalities (link b D ∪ univ.biUnion
      (fun i : Fin k => (Q i).image (rename i.val)))).card ≤ ∑ i, (inequalities (Q i)).card := by
  let L (i : Fin k) := (inequalities (Q i)).image (rename i.val)
  have sub : inequalities (link b D ∪
      univ.biUnion (fun i : Fin k => (Q i).image (rename i.val))) ⊆ univ.biUnion L := by
    intro r hr
    obtain ⟨mem,le⟩ := mem_filter.mp hr
    rcases mem_union.mp mem with eq | m
    · exact False.elim (Bool.false_ne_true (le.symm.trans (link_eq _ _ _ eq)))
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp m
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,le⟩,rfl⟩⟩
  exact ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)

theorem le_count (T : Tree α Unit) :
    (inequalities (compile T)).card ≤ T.leaves * (Fintype.card α+1) := by
  induction T with
  | done U v =>
    rw [Tree.leaves,one_mul,compile]
    exact (card_le_card (filter_subset ..)).trans (terminal_size _)
  | ask b k D T ih =>
    rw [compile,Tree.leaves,sum_mul]
    exact (node_inequalities b D (fun i => compile (T i))).trans (sum_le_sum fun i _ => ih i)

variable {β : Type}

def addresses : Tree α β → Finset (List ℕ)
  | .done _ _ => {[]}
  | .ask _ k _ T => insert [] (univ.biUnion (fun i : Fin k =>
      (addresses (T i)).image (List.cons i.val)))

omit [Fintype α] in
theorem addr_count (T : Tree α β) : (addresses T).card ≤ T.nodes := by
  induction T with
  | done => simp [addresses,Tree.nodes]
  | ask b k D T ih =>
    rw [addresses,Tree.nodes,add_comm]
    exact (card_insert_le ..).trans (Nat.add_le_add_right
      (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans (ih i))) _)

omit [Fintype α] in
theorem root_addr (T : Tree α β) : [] ∈ addresses T := by
  cases T <;> simp [addresses]

omit [Fintype α] in
theorem child_addr (b : Bool) (D : Fin k → Finset α) (T : Fin k → Tree α β)
    (i : Fin k) {p : List ℕ} (h : p ∈ addresses (T i)) :
    i.val::p ∈ addresses (.ask b k D T) := by
  rw [addresses]
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ h⟩)

theorem node_covered (b : Bool) (D E : Fin k → Finset α) (T : Fin k → Tree α β)
    (Q : Fin k → System α)
    (ih : ∀ i, ∀ r ∈ Q i, ∀ x ∈ r.2.1 ∪ r.2.2, x.1 ∈ addresses (T i))
    (r : Row α) (hr : r ∈ link b E ∪ univ.biUnion (fun i : Fin k => (Q i).image (rename i.val)))
    (x : Col α) (hx : x ∈ r.2.1 ∪ r.2.2) : x.1 ∈ addresses (.ask b k D T) := by
  rcases mem_union.mp hr with m | m
  · unfold link at m
    split at m
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp m
      rcases mem_union.mp hx with h | h
      · rw [mem_singleton.mp h]; exact root_addr _
      · rw [mem_singleton.mp h]; exact child_addr _ _ _ i (root_addr _)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp m
      rcases mem_union.mp hx with h | h
      · rw [mem_singleton.mp h]; exact root_addr _
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact child_addr _ _ _ i (root_addr _)
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp m
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    change x ∈ s.2.1.image (child i.val) ∪ s.2.2.image (child i.val) at hx
    rw [← image_union] at hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact child_addr _ _ _ i (ih i s hs y hy)

theorem covered (T : Tree α Unit) (r : Row α) (hr : r ∈ compile T)
    (x : Col α) (hx : x ∈ r.2.1 ∪ r.2.2) : x.1 ∈ addresses T := by
  induction T generalizing x r with
  | done U =>
    rw [compile,terminal] at hr
    rcases mem_insert.mp hr with rfl | m
    · rcases mem_union.mp hx with l | r
      · obtain ⟨v,_,rfl⟩ := mem_image.mp l; exact root_addr _
      · rw [mem_singleton.mp r]; exact root_addr _
    · obtain ⟨v,_,rfl⟩ := mem_image.mp m
      simp only [empty_union,mem_singleton] at hx
      rw [hx]; exact root_addr _
  | ask b k D T ih =>
    rw [compile] at hr
    exact node_covered b D D T (fun i => compile (T i)) ih r hr x hx

theorem columns_le (T : Tree α β) (Q : System α)
    (inside : ∀ r ∈ Q, ∀ x ∈ r.2.1 ∪ r.2.2, x.1 ∈ addresses T) :
    (columns Q).card ≤ T.nodes*(Fintype.card α+1) := by
  have sub : columns Q ⊆ addresses T ×ˢ univ := by
    intro x hx
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rcases mem_union.mp hx with h | h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact root_addr _
    · obtain ⟨r,hr,hx⟩ := mem_biUnion.mp h
      exact inside r hr x hx
  exact (card_le_card sub).trans (by rw [card_product,card_univ,Fintype.card_option]
                                     exact Nat.mul_le_mul_right _ (addr_count _))

theorem columns_size (T : Tree α Unit) : (columns (compile T)).card ≤ T.nodes*(Fintype.card α+1) :=
  columns_le T _ (covered T)

end Lemmata.PerfectComm.StabGen.LP
