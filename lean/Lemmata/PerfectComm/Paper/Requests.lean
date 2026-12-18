module

public import Lemmata.PerfectComm.Paper.Route

@[expose] public section

/-! The two reassignment lemmas, including the sample size and both
failure probabilities from §5. No induced-graph assumption is needed
outside X. The list argument accepts repetitions. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Colored
open Lemmata.PerfectComm.Iterated Lemmata.PerfectComm.Multi
variable {α : Type} {V X : Finset α} {G E : SimpleGraph α} {w : α → ℝ}
  {m D b k e : ℕ} {p q η : ℝ} {d : α → ℕ} {f : Bool} {l : Logbook α}

namespace Sample
/-- The probability of a clean sample with no unfinished branch is
at least one half. This estimate does not condition on a coloring. -/
theorem success_probability (nn : NN w) (pw : 0 < Weighted.mass w V) (xv : X ⊆ V)
    (pd : 1 ≤ D) (eq : Weighted.mass w V = D*p) (pe : 0 ≤ η) (marks : Sparse E w X η)
    (size : (trials m D : ℝ)^2*η ≤ Weighted.mass w V/4) (G : SimpleGraph α) (d : α → ℕ) :
    1/2 * Weighted.mass w V ^ trials m D ≤ chance w V (trials m D) (fun l =>
      ClearOn E X l.toFinset ∧ ¬ unfinished G w X d p (fun _ : Fin m => X) l) := by
  apply le_trans _ (difference nn _ _ _ _)
  linarith only [clear_probability nn pw pe marks size,unfinished_probability nn pw xv pd eq m G d]

/-- Lemma 5.1. In unnormalized units p = W/D. Allowing extra marked
pairs that are not edges of G makes the result slightly stronger. -/
theorem multicoloring (pg : PerfectOn G X) (nn : NN w) (pw : 0 < Weighted.mass w V) (xv : X ⊆ V)
    (pd : 1 ≤ D) (eq : Weighted.mass w V = D*p) (pe : 0 ≤ η) (marks : Sparse E w X η)
    (cap : RequestBound G E X d m) (size : (trials m D : ℝ)^2*η ≤ Weighted.mass w V/4) :
    Enough d G w p m X := by
  have good := success_probability nn pw xv pd eq pe marks size G d
  obtain ⟨l,_,_,clear,stop⟩ := chance_exists (lt_of_lt_of_le (by positivity) good) nn
  exact follow nn l (fun _ => le_rfl) (feasible_sample pg cap clear) stop
end Sample

/-- Keep all positions on the indicated side, with multiplicity. -/
def sideList (f : Bool) (l : Logbook α) : Logbook α := l.filter fun z => z.1 == f

lemma side_length (f : Bool) (l : Logbook α) : (sideList f l).length = slots f l := by
  induction l with
  | nil => simp [sideList,slots]
  | cons z l ih =>
    obtain ⟨g,T⟩ := z
    by_cases h : f = g
    · subst g
      simp [sideList,slots,← ih,add_comm]
    · simp [sideList,slots,h,Ne.symm h,← ih]

lemma side_hits (f : Bool) (l : Logbook α) (x : α) : hits f x (sideList f l) = hits f x l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨g,T⟩ := z
    by_cases h : f = g
    · subst g
      simp [sideList,hits,← ih]
    · simp [sideList,hits,h,Ne.symm h,← ih]

def marked (G : SimpleGraph α) (f : Bool) (l : Logbook α) : SimpleGraph α where
  Adj x y := (color G f).Adj x y ∧ ∃ T, (f,T) ∈ l ∧ x ∈ T ∧ y ∈ T
  symm := by constructor; rintro x y ⟨a,T,h,u,v⟩; exact ⟨a.symm,T,h,v,u⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem marked_sparse (nn : NN w) (pq : 0 ≤ q) (logs : Logged G w q l)
    (len : slots f l ≤ 2*m) (X : Finset α) :
    Sparse (marked G f l) w X (2*m*q) := by
  have sub : Logged G w q (sideList f l) :=
    fun b T h => logs b T (List.mem_filter.mp h).1
  intro x _
  obtain ⟨B,hb,hit⟩ := block_one nn pq sub x
  have bd : Weighted.mass w B ≤ 2*m*q := by
    rw [side_length] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) pq)
  apply le_trans _ bd
  apply nn.mono
  intro y hy
  obtain ⟨_,adj,T,h,tx,ty'⟩ := mem_nbr.mp hy
  exact hit f T (List.mem_filter.mpr ⟨h,by simp⟩) tx y ty' adj

theorem demand_bound (G : SimpleGraph α) (len : slots f l ≤ 2*m) (X : Finset α) :
    RequestBound (color G f) (marked G f l) X (demand f l) m := by
  intro K _ cl indep
  have clear : Clear G (sideList f l) K := by
    intro g T h x xk tx y yk ty' adj
    obtain ⟨mem,eq⟩ := List.mem_filter.mp h
    have e : g = f := by simpa using eq
    subst g
    exact indep xk yk adj.ne ⟨adj,T,mem,tx,ty'⟩
  have le := Multi.tally clear (K:=K) le_rfl cl
  simp_rw [side_hits] at le
  have size := le.trans (slot_len _ _)
  rw [side_length] at size
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [mul_sum]
  exact (sum_le_sum (fun x _ => Nat.mul_div_le (hits f x l) 2)).trans (size.trans len)

lemma trials_le (hm : 1 ≤ m) (hd : 1 ≤ D) :
    (trials m D : ℝ) ≤ 12*(m:ℝ)^2*D^2 := by
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have t : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  unfold trials
  push_cast
  have b : 1 ≤ (m:ℝ)^2*D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) t
  calc
    _ ≤ 4*(D:ℝ)*(2*m*(m*D)+(m:ℝ)^2*D) := by gcongr; linarith
    _ = _ := by ring

/-- Lemma 4.4. The sets may extend outside X in the input. Intersecting
each with X gives the same requests on X and can only reduce degrees. -/
theorem requests (nn : NN w) (pw : 0 < Weighted.mass w V) (xv : X ⊆ V)
    (pg : PerfectOn (color G f) X) (hm : 1 ≤ m) (mb : m ≤ 2^b)
    (scale : 4*k+5*b+20 ≤ e) (len : slots f l ≤ 2*m)
    (logs : Logged G w (5*Weighted.mass w V/2^e) l) :
    Enough (demand f l) (color G f) w (Weighted.mass w V / 2^k) m X := by
  let D := 2^k
  have hd : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
  have pd : 0 < (D:ℝ) := by exact_mod_cast hd
  apply Sample.multicoloring (D:=D) pg nn pw xv hd (by unfold D; push_cast; field_simp)
    (by positivity : 0 ≤ (2:ℝ)*m*(5*Weighted.mass w V/2^e))
    (marked_sparse nn (by positivity) logs len X) (demand_bound G len X)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (trials_le hm hd) 2)
    (by positivity : 0 ≤ (2:ℝ)*m*(5*Weighted.mass w V/2^e))).trans
  have size : (m:ℝ)^5 * (D:ℝ)^4 * 5760 ≤ 2^e := by
    calc
      _ ≤ ((2:ℝ)^b)^5 * ((2:ℝ)^k)^4 * 2^20 := by
        have um : (m:ℝ) ≤ 2^b := by exact_mod_cast mb
        unfold D
        push_cast
        gcongr
        norm_num
      _ = 2^(4*k+5*b+20) := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]; ring_nf
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) scale
  field_simp
  linarith only [mul_le_mul_of_nonneg_right size pw.le,size]

end Lemmata.PerfectComm.Paper
