module

public import Lemmata.PerfectComm.Deterministic.IntegerSearch
public import Lemmata.PerfectComm.Perfect

@[expose] public section

/-! A deterministic stable set meeting a specified family of cliques.
The family is explicit. Perfection is used in the proof of the decision
test, never as an oracle in the algorithm. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Hit
open Finset Classical Lemmata.PerfectComm

variable {α : Type} {G : SimpleGraph α} {A V T K : Finset α} {R : Finset (Finset α)}
  {f : α → ℕ} {b q e : ℕ}

def Answer (G : SimpleGraph α) (R : Finset (Finset α)) (A T : Finset α) :=
  T ⊆ A ∧ G.IsIndepSet (T : Set α) ∧ ∀ K ∈ R, (K ∩ T).Nonempty

theorem atMostOne (cl : G.IsClique (K : Set α)) (st : G.IsIndepSet (T : Set α)) :
    (K ∩ T).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact by_contra fun ne => st (mem_inter.mp hx).2 (mem_inter.mp hy).2 ne
    (cl (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne)

theorem sum_count (S : ℕ → Finset α)
    (cnt : ∀ x, f x = ∑ i ∈ range b, bit (x ∈ S i)) (K : Finset α) :
    ∑ x ∈ K, f x = ∑ i ∈ range b, (K ∩ S i).card := by
  simp_rw [cnt]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => num_inter _ _

/-- If every required clique misses at most e colors, fewer than b
colors can be bad. This includes the case of exact saturation. -/
theorem one_color (col : Coloring G f b)
    (cl : ∀ K ∈ R, G.IsClique (K : Set α))
    (near : ∀ K ∈ R, b ≤ (∑ x ∈ K, f x) + e)
    (few : R.card * e < b) (off : ∀ x ∉ A, f x = 0) :
    ∃ T, Answer G R A T := by
  obtain ⟨S,st,cnt⟩ := col
  have sub (i) (hi : i ∈ range b) : S i ⊆ A := by
    intro x hx
    by_contra out
    have le := single_le_sum (f:=fun j => bit (x ∈ S j)) (fun _ _ => Nat.zero_le _) hi
    rw [← cnt,off x out] at le
    simp [bit,hx] at le
  by_contra miss
  have step (i) (hi : i ∈ range b) :
      (∑ K ∈ R, (K ∩ S i).card) + 1 ≤ R.card := by
    have no : ¬∀ K ∈ R, (K ∩ S i).Nonempty := fun yes =>
      miss ⟨S i,sub i hi,st i hi,yes⟩
    push Not at no
    obtain ⟨L,hL,empty⟩ := no
    apply Nat.succ_le_of_lt
    have lt : (∑ K ∈ R, (K ∩ S i).card) < ∑ _ ∈ R, (1:ℕ) := by
      apply sum_lt_sum (fun K hk => atMostOne (cl K hk) (st i hi))
      exact ⟨L,hL,by simp [empty]⟩
    simpa using lt
  have lower := sum_le_sum near
  have upper := sum_le_sum step
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at upper lower
  rw [sum_comm] at upper
  simp_rw [← sum_count S cnt] at upper
  rw [mul_comm b] at upper
  omega

variable [Fintype α]

def rows (G : SimpleGraph α) (A : Finset α) (b : ℕ) :=
  (choices A b).filter fun K : Finset α => G.IsClique (K : Set α)

def wanted (R : Finset (Finset α)) (A : Finset α) := R.image fun K => K ∩ A

def gridSize (R : Finset (Finset α)) : ℕ := 2 * Fintype.card α * R.card + 1

variable [Labels α]

/-- At most (|A|+1)^b clique rows. The integer search itself has
|V| Q²+1 steps, each a scan over the two explicit row tables. -/
def test (G : SimpleGraph α) (R : Finset (Finset α)) (b : ℕ) (A : Finset α) :=
  let C := rows G A b
  let L := wanted R A
  let Q := gridSize R
  Grid.Fits C L Q (Fintype.card α) (Grid.solve C L Q)

theorem complete (h : Answer G R A T) (b : ℕ) : test G R b A := by
  let Q := gridSize R
  let g (x : α) := if x ∈ T then Q else 0
  have eq (S : Finset α) : ∑ x ∈ S, g x = (S ∩ T).card * Q := by
    simp only [g,sum_ite_mem,sum_const,smul_eq_mul]
  refine Grid.complete (g:=g) ⟨?_,?_⟩ (fun x => by unfold g; split <;> simp [Q])
  · intro S hs
    rw [eq,add_zero]
    exact (Nat.mul_le_mul_right Q (atMostOne (mem_filter.mp hs).2 h.2.1)).trans_eq (one_mul _)
  · intro S hs
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hs
    obtain ⟨x,hx⟩ := h.2.2 _ hK
    obtain ⟨xk,xt⟩ := mem_inter.mp hx
    rw [eq,add_zero]
    exact Nat.le_mul_of_pos_left _ (card_pos.mpr
      ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xk,h.1 xt⟩,xt⟩⟩)

def Width (G : SimpleGraph α) (V : Finset α) (b : ℕ) :=
  ∀ K : Finset α, K ⊆ V → G.IsClique (K : Set α) → K.card ≤ b

omit [Labels α] in
theorem sound_grid (pg : Perfect G) (wid : Width G A b)
    (cl : ∀ K ∈ R, G.IsClique (K : Set α))
    (ok : Grid.Fits (rows G A b) (wanted R A) (gridSize R) (Fintype.card α) f) :
    ∃ T, Answer G R A T := by
  let n := Fintype.card α
  let g (x : α) := if x ∈ A then f x else 0
  have eq (K : Finset α) : ∑ x ∈ K, g x = ∑ x ∈ K ∩ A, f x :=
    sum_ite_mem ..
  have load : Load G g (gridSize R + n) := by
    intro K hK
    rw [eq]
    have kc : G.IsClique ((K ∩ A : Finset α) : Set α) :=
      fun _ hx _ hy ne => hK (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
    exact ok.1 _ (mem_filter.mpr ⟨mem_choices.mpr ⟨inter_subset_right,
      wid _ inter_subset_right kc⟩,kc⟩)
  apply one_color (pg.weighted load) cl (e:=2*n)
  · intro K hK
    rw [eq]
    have lb := ok.2 _ (mem_image_of_mem (fun L => L ∩ A) hK)
    change gridSize R ≤ (∑ x ∈ K ∩ A, f x) + n at lb
    omega
  · unfold gridSize n
    rw [mul_comm R.card]
    omega
  · intro x hx
    exact ite_eq_right hx

theorem correct (pg : Perfect G) (wid : Width G A b)
    (cl : ∀ K ∈ R, G.IsClique (K : Set α)) :
    test G R b A ↔ ∃ T, Answer G R A T :=
  ⟨fun h => sound_grid pg wid cl h,fun ⟨_,h⟩ => complete h b⟩

def shrink (G : SimpleGraph α) (R : Finset (Finset α)) (b : ℕ) : ℕ → Finset α → Finset α
  | 0,A => A
  | m+1,A =>
    let L := A.filter fun x => test G R b (A.erase x)
    if ne : L.Nonempty then shrink G R b m (A.erase (least L ne)) else A

theorem shrink_ok (pg : Perfect G) (wid : Width G A b)
    (cl : ∀ K ∈ R, G.IsClique (K : Set α)) (yes : ∃ T, Answer G R A T)
    {m : ℕ} (size : A.card ≤ m) : Answer G R A (shrink G R b m A) := by
  induction m generalizing A with
  | zero =>
    rw [shrink]
    obtain ⟨T,ans⟩ := yes
    have eq := eq_of_subset_of_card_le ans.1 (size.trans (Nat.zero_le _))
    rwa [eq] at ans
  | succ m ih =>
    rw [shrink]
    split
    next ne =>
      let x := least _ ne
      obtain ⟨xa,ok⟩ := mem_filter.mp (least_mem _ ne)
      have small : Width G (A.erase x) b :=
        fun K sub => wid K (sub.trans (erase_subset ..))
      have low := card_erase_lt_of_mem xa
      have use := ih small ((correct pg small cl).mp ok) (by unfold x; omega)
      exact ⟨use.1.trans (erase_subset ..),use.2⟩
    next no =>
      obtain ⟨T,ans⟩ := yes
      have sub : A ⊆ T := by
        intro x hx
        by_contra miss
        have sub : T ⊆ A.erase x :=
          fun y hy => mem_erase.mpr ⟨fun eq => miss (eq ▸ hy),ans.1 hy⟩
        exact no ⟨x,mem_filter.mpr ⟨hx,complete ⟨sub,ans.2⟩ b⟩⟩
      exact (Subset.antisymm ans.1 sub) ▸ ans

end Lemmata.PerfectComm.StabGen.Hit
