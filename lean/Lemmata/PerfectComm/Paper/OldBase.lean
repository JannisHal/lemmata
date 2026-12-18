module

public import Lemmata.PerfectComm.Paper.Cap

@[expose] public section

/-! Initial lists without a high-degree index. The outer induction counts
successful large deletions and discounts. The inner induction counts
successive small deletions in the publicly computed run. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Old
open Finset Classical
open StabGen (Tree Checked)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {U V X : Finset α}
  {l : Logbook α} {w : α → ℝ} {h i n : ℕ}

def bits (h : ℕ) := 42200*h
def cost (h n : ℕ) := n * (bits h + bits h)
abbrev Post (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (h : ℕ) :=
  Valid G w V (length h) 4 (24*h) (2^13*h) 0

private structure State (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (h n : ℕ) (U : Finset α) (l : Logbook α) : Prop where
  sub : U ⊆ V
  len : l.length+n ≤ length h
  log : Logged G w (Weighted.mass w V / 2^(2^13*h)) l
  progress : value w h U l * rate^n ≤ goal h (Weighted.mass w V)

private def Solved (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (h n : ℕ) :=
  ∀ U l, State G w V h n U l → Plan G (Post G w V h) U (cost h n)

private lemma State.delete (s : State G w V h n U l) (nn : NN w) (X : Finset α) :
    State G w V h n (U \ X) l := by
  refine ⟨sdiff_subset.trans s.sub,s.len,s.log,?_⟩
  have sm : value w h (U \ X) l ≤ value w h U l := by
    rw [value,fresh_del]
    exact (damp_nn nn _ _).mono sdiff_subset
  exact (mul_le_mul_of_nonneg_right sm (pow_nonneg (by norm_num [rate] : 0 ≤ rate) n)).trans
    s.progress

private lemma run (free : Free G) (nn : NN w) (pw : 0 < Weighted.mass w V)
    (ph : 1 ≤ h) (next : Solved G w V h n)
    (s : State G w V h (n+1) U l)
    (paid : value w h U l * 2^budget h ≤ (i:ℝ)*Weighted.mass w V) :
    ∃ L : Run α, Legal G L ∧ L.length ≤ i ∧
      ∀ j, Plan G (Post G w V h) (U \ drop L j) (cost h n) := by
  induction i generalizing U with
  | zero =>
    have sm : value w h U l ≤ goal h (Weighted.mass w V) := by
      have zero : value w h U l ≤ 0 := by
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^budget h)
        simpa using paid
      exact zero.trans (by unfold goal; positivity)
    have ok := finish ph nn pw s.sub (by have := s.len; omega) s.log sm
    exact ⟨[],by simp [Legal],le_rfl,fun _ => by simp only [drop,sdiff_empty]; exact .done ok⟩
  | succ i ih =>
    by_cases active : goal h (Weighted.mass w V) < value w h U l
    · have pos : 0 < value w h U l := (show 0 < goal h (Weighted.mass w V) by unfold goal; positivity).trans active
      obtain ⟨f,out⟩ := polynomial free (damp_nn nn 4 l) pos (E h)
      have bound := s.len
      rcases out with ⟨A,az,B,bz,am,bm,anti⟩ | ⟨X,xz,xm,sp⟩
      · have early := next (U \ A) l ⟨sdiff_subset.trans s.sub,by omega,s.log,
          advance s.progress (delete_gain nn az am)⟩
        obtain ⟨L,leg,len,rest⟩ := ih (s.delete nn B) (small_step bz bm active paid)
        refine ⟨⟨f,A,B⟩::L,?_,Nat.succ_le_succ len,?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | later
          · exact anti
          · exact leg t later
        intro j
        rw [drop]
        split
        · exact early
        · have eq (Z : Finset α) : U \ (B ∪ Z) = (U \ B) \ Z := by ext; simp; tauto
          rw [eq]
          exact rest _
      · have later := next U ((f,X)::l) ⟨s.sub,by rw [List.length_cons]; omega,
          s.log.cons (original nn s.sub xz sp),advance s.progress (record_gain nn xz xm f)⟩
        exact ⟨[],by simp [Legal],Nat.zero_le _,fun _ => by simpa [drop] using later⟩
    · have ok := finish ph nn pw s.sub (by have := s.len; omega) s.log (le_of_not_gt active)
      exact ⟨[],by simp [Legal],Nat.zero_le _,fun _ => by
        simp only [drop,sdiff_empty]; exact .done ok⟩

lemma report_size (ph : 1 ≤ h) : 2^budget h + 1 ≤ 2^bits h := by
  calc
    _ ≤ 2^(budget h+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^budget h := by positivity
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold budget E bits; omega)

private lemma solve (free : Free G) (nn : NN w) (pw : 0 < Weighted.mass w V)
    (ph : 1 ≤ h) (n : ℕ) : Solved G w V h n := by
  induction n with
  | zero =>
    intro U l s
    exact .done (finish ph nn pw s.sub (by simpa using s.len) s.log (by simpa using s.progress))
  | succ n ih =>
    intro U l s
    have paid : value w h U l * 2^budget h ≤ (Nat.cast ((2:ℕ)^budget h) : ℝ)*Weighted.mass w V := by
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (value_le nn s.sub _ _) (by positivity)
    obtain ⟨L,leg,len,ok⟩ := run (i:=2^budget h) free nn pw ph ih s paid
    exact .ask L leg (by unfold bits; omega)
      ((Nat.succ_le_succ len).trans (report_size ph))
      (by unfold cost; rw [Nat.succ_mul,add_comm]) ok

/-- Public execution uses exactly the earlier prefix by drop_exact.
Every possible answer has the specified length, sparsity and progress. -/
theorem plan (free : Free G) (nn : NN w) (pw : 0 < Weighted.mass w V) (ph : 1 ≤ h) :
    Plan G (Post G w V h) V (cost h (length h)) :=
  solve free nn pw ph _ V [] ⟨le_rfl,by simp,by simp [Logged],start ph pw.le⟩

lemma cost_le (h : ℕ) : cost h (length h) ≤ 2^17*length h*h := by
  unfold cost bits
  calc
    _ = (42200+42200)*length h*h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

private lemma tree (free : Free G) (ph : 1 ≤ h) (V : Finset α) (w : α → ℝ) :
    ∃ T : Tree α (Report α), NN w →
      Checked G V (2^17*length h*h) T (Post G w V h) := by
  by_cases nn : NN w
  · by_cases pw : 0 < Weighted.mass w V
    · obtain ⟨T,ok⟩ := (plan free nn pw ph).checked (fun _ _ => closed nn pw) le_rfl
      exact ⟨T,fun _ => ok.pad (cost_le h)⟩
    · exact ⟨.done V (∅,[]),fun _ => .done (Valid.empty
        (le_antisymm (le_of_not_gt pw) (nn.pos V)))⟩
  · exact ⟨.done V (∅,[]),fun p => (nn p).elim⟩

/-- Lemma oldbase as a stage in the shared deletion-tree interface. -/
theorem oldbase (free : Free G) (ph : 1 ≤ h) :
    ∃ build : Routine α, Stage G (2^171*h) 4 (24*h) (2^13*h) 0 (2^17*(2^171*h)*h) build := by
  choose build ok using tree free ph
  exact ⟨build,ok⟩

end Lemmata.PerfectComm.Paper.Old
