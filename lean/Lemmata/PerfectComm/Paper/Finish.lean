module

public import Lemmata.PerfectComm.Paper.Stage
public import Lemmata.PerfectComm.Deterministic.Finish

@[expose] public section

/-! Final tests on either candidate set. The cost of a name only depends
on the size of the public domain of the current call. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {U T V Z : Finset α} {ρ : Report α}
  {m a t e r L : ℕ} {f : Bool}

private lemma reply {B I : Finset α} (small : B.card ≤ 1) :
    B ∩ I = if Disjoint B I then ∅ else B := by
  split
  next h => exact disjoint_iff_inter_eq_empty.mp h
  next h =>
    obtain ⟨x,xb,xi⟩ := not_disjoint_iff.mp h
    exact inter_eq_left.mpr (fun y yb => card_le_one.mp small x xb y yb ▸ xi)

/-- A name or the empty answer in L bits and one membership bit. -/
lemma single_test (cap : T.card < 2^L) (st : (color G f).IsIndepSet (T : Set α)) :
    Locates G T (L+1) := by
  let msg (I : Finset α) : choices T 1 :=
    if h : (I ∩ T).card ≤ 1 then ⟨I ∩ T,mem_choices.mpr ⟨inter_subset_right,h⟩⟩
    else ⟨∅,mem_choices.mpr ⟨empty_subset _,by simp⟩⟩
  have size : Fintype.card (choices T 1) ≤ 2^L := by
    rw [Fintype.card_coe]
    exact (choices_size ..).trans (by simpa using cap)
  apply Computes.ask (b:=1) f msg size le_rfl
  intro i
  let B := i.val
  let test (I : Finset α) := decide (Disjoint B I)
  apply Computes.ask (a:=1) (b:=0) (!f) test (by simp) le_rfl
  intro j
  apply Computes.done (if j then ∅ else B)
  rintro K S ⟨⟨hp,name⟩,ans⟩
  have cl : (color G f).IsClique (side f K S : Set α) :=
    fun _ hx _ hy ne => side_clique hp f hx hy ne
  have small := Hit.atMostOne cl st
  have eq : side f K S ∩ T = B := by
    unfold B
    rw [← name]
    simp only [msg,dite_eq_left small]
  have work : common T K S = B ∩ side (!f) K S := by
    rw [← eq]
    cases f <;> ext <;> simp [common,side] <;> tauto
  rw [work,reply (mem_choices.mp i.property).2,← ans]
  simp [test,B]

lemma list_tests {A : Finset (Finset α)}
    (ok : ∀ T ∈ A, T.card < 2^L ∧ (color G f).IsIndepSet (T : Set α)) :
    Locates G (A.biUnion id) (A.card * (L+1)) := by
  induction A using Finset.induction_on with
  | empty => exact .done ∅ (by simp [common])
  | @insert T A ht ih =>
    rw [biUnion_insert,card_insert_of_notMem ht,Nat.succ_mul,add_comm]
    have h := ok T (mem_insert_self ..)
    exact union_locates (single_test h.1 h.2) (ih (fun S hs => ok S (mem_insert_of_mem hs)))

/-- Lemma finish. A covered vertex can be named on either list. The result
of all the tests is the entire common set on the active domain. -/
theorem finish (h : Valid G Finish.white V m a t e r Z ρ)
    (cap : V.card < 2^L) (tl : L ≤ t) (el : L ≤ e) :
    Z \ ρ.1 = Finish.touched ρ.2 true ∪ Finish.touched ρ.2 false ∧
    (∀ f T, (f,T) ∈ ρ.2 → (color G f).IsIndepSet (T : Set α)) ∧
    Locates G (Z \ ρ.1) (2*m*(L+2)) := by
  have covered := Finish.covered h.active cap tl
  have inside (f : Bool) : Finish.touched ρ.2 f ⊆ Z \ ρ.1 :=
    flat_sub (fun T ht => h.listed _ _ (lane_mem.mp ht))
  have eq := Subset.antisymm covered (union_subset (inside true) (inside false))
  have stable (f T) (mem : (f,T) ∈ ρ.2) :=
    Finish.stable (h.active.log _ _ mem) cap el
  have ask (f : Bool) : Locates G (Finish.touched ρ.2 f) (m*(L+1)) := by
    apply Computes.pad (a:=(lane ρ.2 f).card*(L+1)) _
      (Nat.mul_le_mul_right _ ((lane_size ..).trans (h.active.len f)))
    apply list_tests (f:=f)
    intro T ht
    have mem := lane_mem.mp ht
    have sub := (h.listed _ _ mem).trans (sdiff_subset.trans h.subset)
    exact ⟨(card_le_card sub).trans_lt cap,stable f T mem⟩
  refine ⟨eq,stable,?_⟩
  rw [eq]
  exact (union_locates (ask true) (ask false)).pad (by rw [two_mul,add_mul]; gcongr <;> omega)

end Lemmata.PerfectComm.Paper
