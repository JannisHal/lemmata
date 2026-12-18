module

public import Lemmata.PerfectComm.Paper.Close

@[expose] public section

/-! Bound the close neighborhood of any set of representatives. Each
neighbor is charged for all the positions it shares with its center. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Old
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)
variable {α : Type} {G : SimpleGraph α} {U X Y N : Finset α}
  {l : Logbook α} {f : Bool} {e m a r : ℕ}

private lemma degree_sum (log : Logged G counting (r / 2^e) l)
    (x : α) (adj : ∀ y ∈ X, (color G f).Adj x y) :
    (∑ y ∈ X, together f x y l) * 2^e ≤ slots f l * r := by
  induction l with
  | nil => simp [together,slots]
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    have tail := ih log.tail
    simp only [together,sum_add_distrib,slots,add_mul]
    refine Nat.add_le_add ?_ tail
    by_cases who : f = g
    · subst g
      simp only [true_and,ite_true,one_mul]
      by_cases xt : x ∈ T
      · simp only [xt,true_and,← card_filter]
        have sub : X.filter (fun y => y ∈ T) ⊆ nbr (color G f) T x :=
          fun y hy => mem_nbr.mpr ⟨(mem_filter.mp hy).2,adj y (mem_filter.mp hy).1⟩
        have h := log f T (List.mem_cons_self ..) x xt
        rw [deg,mass_counting,le_div_iff₀ (by positivity)] at h
        exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (by exact_mod_cast h)
      · simp [xt]
    · simp [who]

def near (G : SimpleGraph α) (f : Bool) (l : Logbook α) (m a : ℕ)
    (Y : Finset α) (x : α) :=
  (nbr (color G f) Y x).filter (Close f l m a x)

def neighbors (G : SimpleGraph α) (f : Bool) (l : Logbook α) (m a : ℕ)
    (Y N : Finset α) := N.biUnion (near G f l m a Y)

lemma neighbor_sub (G : SimpleGraph α) (f : Bool) (l : Logbook α) (m a : ℕ)
    (Y N : Finset α) : neighbors G f l m a Y N ⊆ Y := by
  intro y hy
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
  exact (mem_nbr.mp (mem_filter.mp hx).1).1

lemma near_bound (log : Logged G counting (r / 2^e) l)
    (len : slots f l ≤ m) (pm : 0 < m) (a : ℕ) (Y : Finset α) (x : α) :
    (near G f l m a Y x).card * 2^e ≤ 2*a^2*r := by
  let X := near G f l m a Y x
  have edges (y) (hy : y ∈ X) := (mem_nbr.mp (mem_filter.mp hy).1).2
  have high := (degree_sum log x edges).trans (Nat.mul_le_mul_right r len)
  have low : X.card*m ≤ 2*a^2*(∑ y ∈ X, together f x y l) := by
    have h (y) (hy : y ∈ X) : m ≤ 2*a^2*together f x y l := (mem_filter.mp hy).2
    simpa only [← mul_sum,sum_const,smul_eq_mul] using sum_le_sum h
  apply Nat.le_of_mul_le_mul_left _ pm
  calc
    m * (X.card * 2^e) = X.card*m * 2^e := by ring
    _ ≤ 2*a^2*(∑ y ∈ X, together f x y l) * 2^e := Nat.mul_le_mul_right _ low
    _ ≤ 2*a^2*(m*r) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ high
    _ = _ := by ring

lemma neighbor_bound (log : Logged G counting (r / 2^e) l)
    (len : slots f l ≤ m) (pm : 0 < m) (names : N.card ≤ 2*a) (Y : Finset α) :
    (neighbors G f l m a Y N).card * 2^e ≤ 4*a^3*r := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  apply (sum_le_sum (s:=N) (fun x _ => near_bound log len pm a Y x)).trans
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ names).trans_eq (by ring)

/-- A maximum-cardinality non-close family is maximal. The stronger
choice condition does not cost additional bits. -/
lemma representatives (l : Logbook α) (f : Bool) (m a : ℕ) (X : Finset α) :
    ∃ N ⊆ X, (∀ x ∈ N, ∀ y ∈ N, x ≠ y → ¬Close f l m a x y) ∧
      ∀ y ∈ X, y ∉ N → ∃ x ∈ N, Close f l m a x y := by
  let far (N : Finset α) := ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ¬Close f l m a x y
  let F := X.powerset.filter far
  obtain ⟨N,hn,max⟩ := F.exists_max_image Finset.card (by exact ⟨∅,by simp [F,far]⟩)
  obtain ⟨sub,ok⟩ := mem_filter.mp hn
  have nx := mem_powerset.mp sub
  refine ⟨N,nx,ok,?_⟩
  intro y hy yn
  by_contra! h
  have still : far (insert y N) := by
    intro x hx z hz ne
    rcases mem_insert.mp hx with rfl | xn <;> rcases mem_insert.mp hz with rfl | zn
    · contradiction
    · unfold Close
      rw [together_swap]
      exact h z zn
    · exact h x xn
    · exact ok x xn z zn ne
  have step := max _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy nx),still⟩)
  rw [card_insert_of_notMem yn] at step
  omega

end Lemmata.PerfectComm.Paper.Old
