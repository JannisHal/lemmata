module

public import Lemmata.PerfectComm.Paper.Stage

@[expose] public section

/-! Simultaneous first-deviation messages for Appendix C. Indices start
at zero, and the length of the public run denotes the sentinel. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Old
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {U K S : Finset α} {f : Bool}

structure Test (α : Type) where
  who : Bool
  A : Finset α
  B : Finset α

abbrev Run (α : Type) := List (Test α)
variable {L : Run α}

def Legal (G : SimpleGraph α) (L : Run α) :=
  ∀ t ∈ L, Anti (color G t.who) t.A t.B

def report (f : Bool) (K : Finset α) : Run α → ℕ
  | [] => 0
  | t::ts => if f = t.who ∧ Disjoint K t.A then 0 else report f K ts + 1

/-- All B's before the first A, then that A if it exists. -/
def prefixDrop : Run α → ℕ → Finset α
  | [],_ => ∅
  | t::ts,i => if i = 0 then t.A else t.B ∪ prefixDrop ts (i-1)

/-- Ignore out-of-turn reports. This makes the procedure total even for
impossible messages. -/
def drop : Run α → (Bool → ℕ) → Finset α
  | [],_ => ∅
  | t::ts,i => if i t.who = 0 then t.A else t.B ∪ drop ts (fun b => i b - 1)

/-- Each player separately certifies all of their default deletions
up to their private report. Only some of them enter the public prefix. -/
def own (f : Bool) : Run α → ℕ → Finset α
  | [],_ => ∅
  | t::ts,i =>
    if f = t.who then
      if i = 0 then t.A else t.B ∪ own f ts (i-1)
    else own f ts (i-1)

lemma report_le (f : Bool) (K : Finset α) (L : Run α) : report f K L ≤ L.length := by
  induction L with
  | nil => exact le_rfl
  | cons t ts ih => rw [report,List.length_cons]; split <;> omega

lemma Legal.tail {t : Test α} (h : Legal G (t::L)) : Legal G L :=
  fun i hi => h i (List.mem_cons_of_mem _ hi)

lemma Legal.safe (leg : Legal G L) (cl : (color G f).IsClique (K : Set α)) :
    Disjoint K (own f L (report f K L)) := by
  induction L with
  | nil => simp [own]
  | cons t ts ih =>
    rw [report,own]
    by_cases who : f = t.who
    · rw [ite_eq_left who]
      by_cases yes : Disjoint K t.A
      · simpa only [ite_eq_left (And.intro who yes),ite_true] using yes
      have anti := leg t (List.mem_cons_self ..)
      rw [← who] at anti
      have miss : Disjoint K t.B := by
        obtain ⟨x,hx,xa⟩ := not_disjoint_iff.mp yes
        apply disjoint_left.mpr
        intro y yk yb
        have h := anti x xa y yb
        exact other h (cl hx yk h.ne)
      simp only [who,yes,and_false,ite_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
      rw [← who]
      exact disjoint_union_right.mpr ⟨miss,ih leg.tail⟩
    · simpa only [who,false_and,ite_false,Nat.add_sub_cancel] using ih leg.tail

lemma drop_sub (L : Run α) (i : Bool → ℕ) :
    drop L i ⊆ own true L (i true) ∪ own false L (i false) := by
  induction L generalizing i with
  | nil => simp [drop]
  | cons t ts ih =>
    intro x hx
    rw [drop] at hx
    rw [own,own]
    have tail := ih (fun b => i b - 1)
    split at hx
    next h =>
      cases e : t.who <;> simp only [e] at h <;> simp [h,hx]
    next h =>
      rcases mem_union.mp hx with xb | next
      · cases e : t.who <;> simp only [e] at h <;> simp [h,xb]
      · have child := tail next
        cases e : t.who <;> simp only [e] at h <;>
          simp [h] at child ⊢ <;> tauto

def reports (L : Run α) (K S : Finset α) (b : Bool) := report b (side b K S) L

lemma drop_exact (L : Run α) (K S : Finset α) :
    drop L (reports L K S) =
      prefixDrop L (min (reports L K S true) (reports L K S false)) := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    rw [drop,prefixDrop]
    by_cases miss : Disjoint (side t.who K S) t.A
    · have h : reports (t::ts) K S t.who = 0 := by simp [reports,report,miss]
      rw [ite_eq_left h]
      cases e : t.who <;> rw [e] at h <;> simp [h]
    · have h (b) : reports (t::ts) K S b = reports ts K S b + 1 := by
        have no : ¬ (b = t.who ∧ Disjoint (side b K S) t.A) := by rintro ⟨rfl,h⟩; contradiction
        simp only [reports,report,ite_eq_right no]
      have eq : min (reports (t::ts) K S true) (reports (t::ts) K S false) =
          min (reports ts K S true) (reports ts K S false) + 1 := by rw [h,h]; omega
      rw [eq]
      simp only [h,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [ih]

lemma Legal.common_eq (leg : Legal G L) (game' : game G K S) (U : Finset α) :
    common U K S = common (U \ drop L (reports L K S)) K S := by
  have safe (b : Bool) : Disjoint (side b K S) (own b L (reports L K S b)) :=
    leg.safe (fun _ hx _ hy ne => side_clique game' b hx hy ne)
  ext x
  simp only [common,mem_inter,mem_sdiff]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  intro hx
  rcases mem_union.mp (drop_sub L _ hx) with a | b
  · exact disjoint_left.mp (safe true) h.1.1 a
  · exact disjoint_left.mp (safe false) h.1.2 b

end Lemmata.PerfectComm.Paper.Old
