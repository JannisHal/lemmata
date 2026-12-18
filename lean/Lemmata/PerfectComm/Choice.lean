module

public import Lemmata.PerfectComm.Count

/-! A choice tree either prunes the candidate set or generates too many five-cycles. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical
variable {α : Type}

def keep (W : α → Prop) (R : RelationOn α) (x : α) : α → Prop :=
  fun y => W y ∧ R x y

/-- At each internal node at least m/(q r) moves allow the rest of the script
to be completed. Only the current predicted row is needed. -/
def ForceAt (q : ℕ) (V : Finset α) (R : Bool → RelationOn α) (r : ℕ) :
    List Bool → (α → Prop) → Prop
  | [], W => r * num V W ≤ V.card
  | b::bs, W => V.card ≤ q*r*num V (fun x => ForceAt q V R r bs (keep W (R b) x))

abbrev Force := @ForceAt α 8

def Many (V : Finset α) (r : ℕ) (p : α → Prop) := V.card ≤ 2*r*num V p

private lemma manyStep {V : Finset α} {r : ℕ} {W A B C D : α → Prop}
    (hw : V.card < r*num V W)
    (ha : 8*r*num V A < V.card) (hb : 8*r*num V B < V.card)
    (hc : 8*r*num V C < V.card) (hd : 8*r*num V D < V.card) :
    Many V r (fun x => W x ∧ ¬ A x ∧ ¬ B x ∧ ¬ C x ∧ ¬ D x) := by
  let T (x : α) := W x ∧ ¬ A x ∧ ¬ B x ∧ ¬ C x ∧ ¬ D x
  have bound : num V W ≤ num V T + num V A + num V B + num V C + num V D := by
    unfold num
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases w : W x
    · by_cases a : A x
      · simp [bit,w,a]; omega
      by_cases b : B x
      · simp [bit,w,b]; omega
      by_cases c : C x
      · simp [bit,w,c]; omega
      by_cases d : D x
      · simp [bit,w,d]
      simp [T,bit,w,a,b,c,d]
    · simp [bit,w]
  have h := Nat.mul_le_mul_left r bound
  simp only [mul_add] at h
  change V.card ≤ 2*r*num V T
  simp only [mul_assoc] at ha hb hc hd ⊢
  omega

private lemma liftMany {V : Finset α} {r k : ℕ} {P : α → Prop} {f : α → ℕ}
    (hm : Many V r P) (h : ∀ x, P x → V.card ^ k ≤ (2*r)^k * f x) :
    V.card ^ (k+1) ≤ (2*r)^(k+1) * (∑ x ∈ V, f x) := by
  have lower : num V P * V.card ^ k ≤ (2*r)^k * ∑ x ∈ V, f x := by
    rw [num, sum_mul, mul_sum]
    apply sum_le_sum
    intro x _
    by_cases p : P x
    · simpa [bit,p] using h x p
    · simp [bit,p]
  calc
    _ = V.card * V.card^k := by ring
    _ ≤ (2*r*num V P) * V.card^k := Nat.mul_le_mul_right _ hm
    _ = (2*r)*(num V P * V.card^k) := by ring
    _ ≤ (2*r)*((2*r)^k * ∑ x ∈ V, f x) := Nat.mul_le_mul_left _ lower
    _ = _ := by ring

private lemma fiveMany {V : Finset α} {r : ℕ} {F : α → α → α → α → α → Prop}
    (hm : Many V r (fun a => Many V r (fun b => Many V r (fun c =>
      Many V r (fun d => Many V r (fun e => F a b c d e)))))) :
    V.card^5 ≤ (2*r)^5 * tally V F := by
  unfold tally
  apply liftMany (k:=4) hm
  intro a ha
  apply liftMany (k:=3) ha
  intro b hb
  apply liftMany (k:=2) hb
  intro c hc
  apply liftMany (k:=1) hc
  intro d hd
  rw [pow_one,pow_one]
  exact hd

/-- The nonempty columns of the upper triangle of the five-cycle. -/
def pentagonColumns : List (List Bool) :=
  [[true], [false,true], [false,false,true], [true,false,false,true]]

/-- Read the four scripts as the four columns above the diagonal of the
adjacency matrix of a five-cycle, in cyclic order. -/
theorem column_choice {V : Finset α} {r : ℕ} {R : Bool → RelationOn α}
    (hr : 4 ≤ r) (hm : 0 < V.card)
    (hsmall : (2*r)^5 * tally V (cycles (R true) (R false)) < V.card^5) :
    ∃ bs : List Bool, bs ∈ pentagonColumns ∧ Force V R r bs (fun _ => True) := by
  by_contra! h
  have wide : V.card < r * num V (fun _ => True) := by
    simp only [num,bit,ite_true,sum_const,smul_eq_mul,mul_one]
    exact lt_mul_of_one_lt_left hm (by omega)
  have zero : 8*r*num V (fun _ => False) < V.card := by simpa [num,bit] using hm
  apply hsmall.not_ge
  apply fiveMany
  have ha := h [true] (by decide)
  have hb := h [false,true] (by decide)
  have hc := h [false,false,true] (by decide)
  have hd := h [true,false,false,true] (by decide)
  simp only [Force, ForceAt, not_le] at ha hb hc hd
  apply le_trans (manyStep wide ha hb hc hd)
  apply Nat.mul_le_mul_left
  apply num_mono
  rintro a _ ⟨_,pa,pb,pc,pd⟩
  simp only [not_le] at pa pb pc pd
  apply le_trans (manyStep pa pb pc pd zero)
  apply Nat.mul_le_mul_left
  apply num_mono
  rintro b _ ⟨ab,pb,pc,pd,_⟩
  simp only [not_le] at pb pc pd
  apply le_trans (manyStep pb pc pd zero zero)
  apply Nat.mul_le_mul_left
  apply num_mono
  rintro c _ ⟨ac,pc,pd,_,_⟩
  simp only [not_le] at pc pd
  apply le_trans (manyStep pc pd zero zero zero)
  apply Nat.mul_le_mul_left
  apply num_mono
  rintro d _ ⟨ad,pd,_,_,_⟩
  simp only [not_le] at pd
  apply le_trans (manyStep pd zero zero zero zero)
  apply Nat.mul_le_mul_left
  apply num_mono
  rintro e _ ⟨ae,_,_,_,_⟩
  exact ⟨ab.2,ac.1.2,ad.1.1.2,ae.1.1.1.2,ac.2,ad.1.2,ae.1.1.2,ad.2,ae.1.2,ae.2⟩

/-- Length-only interface for the communication protocol. -/
theorem choice_tree {V : Finset α} {r : ℕ} {R : Bool → RelationOn α}
    (hr : 4 ≤ r) (hm : 0 < V.card)
    (hsmall : (2*r)^5 * tally V (cycles (R true) (R false)) < V.card^5) :
    ∃ bs : List Bool, bs.length ≤ 4 ∧ Force V R r bs (fun _ => True) := by
  obtain ⟨bs,mem,ok⟩ := column_choice hr hm hsmall
  refine ⟨bs,?_,ok⟩
  simp only [pentagonColumns,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

end Lemmata.PerfectComm
