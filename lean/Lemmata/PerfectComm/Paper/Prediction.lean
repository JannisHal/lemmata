module

public import Lemmata.PerfectComm.Forbidden
public import Lemmata.PerfectComm.Bound

@[expose] public section

/-! Appendix D. Set-valued tables and the four actual columns of the pentagon.
Fractions in the statements are cleared over the natural numbers. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical Lemmata.PerfectComm
variable {α : Type} {V : Finset α} {G : SimpleGraph α} {r D : ℕ}

private theorem rectangle_entries (A : RelationOn α) {X Y : Finset α}
    (xv : X ⊆ V) (yv : Y ⊆ V) :
    Count V A (· ∈ X) (· ∈ Y) = ∑ x ∈ X, (Y.filter (A x)).card := by
  have hx : V.filter (· ∈ X) = X := by ext; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => xv h)
  have hy : V.filter (· ∈ Y) = Y := by ext; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => yv h)
  unfold Count
  calc
    _ = ∑ x ∈ V.filter (· ∈ X), ∑ y ∈ V.filter (· ∈ Y), bit (A x y) := by
      simp only [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : x ∈ X
      · simp [h,bit,ite_and]
      · simp [h,bit]
    _ = _ := by
      rw [hx,hy]
      exact sum_congr rfl fun x _ => num_eq Y (A x)

/-- Lemma hf-labels. The bit string is a number below 2^D. -/
theorem prediction_labels (A : α → Finset α) (sub : ∀ x ∈ V, A x ⊆ V) (r : ℕ)
    (hd : 0 < D) :
    ∃ (code : α → Fin (2^D)) (P : α → Finset α),
      (∀ x, P x ⊆ V) ∧ (∀ x z, code x = code z → P x = P z) ∧
      (∀ x ∈ V, r * (A x \ P x).card ≤ V.card) ∧
      ∀ X ⊆ V, ∀ Y ⊆ V, D * (∑ x ∈ X, (P x ∩ Y).card) ≤
        D * (r * ∑ x ∈ X, (A x ∩ Y).card) + V.card ^ 2 := by
  obtain ⟨L⟩ := labels_exist V (fun x y => y ∈ A x) r D hd
  refine ⟨fun x => ⟨L.code x,L.bound x⟩,fun x => V.filter (L.pred x),
    fun _ => filter_subset ..,fun x z e => by dsimp only; rw [L.same _ _ (congrArg Fin.val e)],?_,?_⟩
  · intro x xv
    have eq : A x \ V.filter (L.pred x) =
        V.filter (fun y => y ∈ A x ∧ ¬L.pred x y) := by
      ext y
      simp only [mem_sdiff,mem_filter]
      exact ⟨fun h => ⟨sub x xv h.1,h.1,fun hy => h.2 ⟨sub x xv h.1,hy⟩⟩,
        fun h => ⟨h.2.1,fun p => h.2.2 p.2⟩⟩
    rw [eq]
    have h := L.errors x
    rw [num_eq] at h
    convert! h using 1
    congr!
  · intro X xv Y yv
    have h := L.rect (· ∈ X) (· ∈ Y)
    rw [rectangle_entries _ xv yv,rectangle_entries _ xv yv] at h
    have eq (x) : V.filter (L.pred x) ∩ Y = Y.filter (L.pred x) := by
      ext y
      simp only [mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨yv h.1,h.2⟩,h.1⟩⟩
    have eq' (x) : A x ∩ Y = Y.filter (· ∈ A x) := by ext; simp [and_comm]
    simp_rw [eq,eq']
    apply (Nat.mul_le_mul_left D h).trans
    rw [mul_add]
    apply Nat.add_le_add _ (Nat.mul_div_le ..)
    exact le_of_eq (by congr!)

/-- Lemma hf-count, including the comparison of the intermediate upper
bound with the success threshold. -/
theorem prediction_count (free : NoPentagon G) (hr : 10 ≤ r) (hv : 0 < V.card)
    (L : ∀ b, Labels V (test G b) r (r^20)) :
    r^20 * tally V (cycles (L true).pred (L false).pred) ≤ 10*r^10*V.card^5 ∧
    (2*r)^5 * (10*r^10*V.card^5) < r^20 * V.card^5 := by
  have pr : 0 < r := by omega
  constructor
  · apply (Nat.mul_le_mul_left _ (cycles_upper (L true) (L false) pr (test_free free))).trans
    calc
      _ = 10*r^10*V.card^3 * (V.card^2 / r^20 * r^20) := by ring
      _ ≤ 10*r^10*V.card^3 * V.card^2 := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = _ := by ring
  · have h : 320 < r^5 := lt_of_lt_of_le (by decide : 320 < 10^5) (Nat.pow_le_pow_left hr _)
    calc
      _ = 320*r^15*V.card^5 := by ring
      _ < r^5*r^15*V.card^5 := by gcongr
      _ = _ := by ring

/-- Lemma hf-sequence. The successful sequence belongs to the four
specified columns, including the correct order of the tests. -/
theorem prediction_sequence (free : NoPentagon G) (hr : 10 ≤ r) (hv : 0 < V.card)
    (L : ∀ b, Labels V (test G b) r (r^20)) :
    ∃ bs ∈ pentagonColumns, Force V (fun b => (L b).pred) r bs (fun _ => True) := by
  apply column_choice (by omega) hv
  exact cycles_sparse (L true) (L false) (by omega) hv (test_free free)

end Lemmata.PerfectComm.Paper
