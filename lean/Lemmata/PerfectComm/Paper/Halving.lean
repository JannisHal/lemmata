module

public import Lemmata.PerfectComm.Paper.Finish
public import Lemmata.PerfectComm.Paper.Schedule
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The small-order case in the proof of the bit bound. The first flag
decides who sends a name, so only one name is paid for in a round. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Halving
open Finset Classical
open Lemmata.PerfectComm.Weighted
variable {α : Type} {G : SimpleGraph α} {U V D : Finset α} {P : Promise α}
  {L n b : ℕ}

private lemma name (f : Bool) (dv : D ⊆ V) (size : D.card < 2^L)
    (legal : P ≤ game G)
    (stop : ∀ K S, P K S → Disjoint (side f K S) D → common V K S = ∅)
    (next : ∀ x ∈ D, Locates G (nbr (color G f) V x) b) :
    Computes P (common V) (L + (1+b)) := by
  let msg (I : Finset α) : Option ↥D :=
    if h : ∃ x ∈ D, x ∈ I then some ⟨h.choose,h.choose_spec.1⟩ else none
  have cap : Fintype.card (Option ↥D) ≤ 2^L := by
    rw [Fintype.card_option,Fintype.card_coe]
    exact size
  apply Computes.ask (b:=1+b) f msg cap le_rfl
  intro i
  cases i with
  | none =>
    apply Computes.done ∅
    rintro K S ⟨hp,eq⟩
    apply stop K S hp
    apply disjoint_left.mpr
    intro x hx xd
    have h : ∃ y ∈ D, y ∈ side f K S := ⟨x,xd,hx⟩
    simp [msg,h] at eq
  | some x =>
    have sent (I : Finset α) (he : msg I = some x) : x.val ∈ I := by
      by_cases h : ∃ y ∈ D, y ∈ I
      · have eq : h.choose = x.val := congrArg Subtype.val
          (Option.some.inj (show some (⟨h.choose,h.choose_spec.1⟩ : ↥D) = some x by
            simpa only [msg,dite_eq_left h] using he))
        exact eq ▸ h.choose_spec.2
      · simp [msg,h] at he
    apply Computes.ask (a:=1) (b:=b) (!f) (fun I => decide (x.val ∈ I)) (by simp) le_rfl
    intro ans
    cases ans with
    | true =>
      apply Computes.done {x.val}
      rintro K S ⟨⟨hp,eq⟩,yes⟩
      have own := sent _ eq
      have hit : x.val ∈ side (!f) K S := of_decide_eq_true yes
      have both : x.val ∈ K ∩ S := by cases f <;> exact mem_inter.mpr (by constructor <;> assumption)
      have small := StabGen.Hit.atMostOne (legal K S hp).1 (legal K S hp).2
      exact Subset.antisymm
        (fun y hy => mem_singleton.mpr (card_le_one.mp small y (mem_inter.mp hy).1 _ both))
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨both,dv x.property⟩))
    | false =>
      apply (next x x.property).mono (fun K S h => legal K S h.1.1) le_rfl
      rintro K S ⟨⟨hp,eq⟩,no⟩
      have out : x.val ∉ side (!f) K S := of_decide_eq_false no
      apply Subset.antisymm _ (inter_subset_inter le_rfl (nbr_sub ..))
      intro y hy
      obtain ⟨both,yv⟩ := mem_inter.mp hy
      obtain ⟨yk,ys⟩ := mem_inter.mp both
      have ne : x.val ≠ y := fun e => out (e.symm ▸ common_side yk ys (!f))
      exact mem_inter.mpr ⟨both,mem_nbr.mpr ⟨yv,
        side_clique (legal K S hp) f (sent _ eq) (common_side yk ys f) ne⟩⟩

theorem halve (G : SimpleGraph α) (size : V.card < 2^n) (cap : V.card < 2^L) :
    Locates G V (n*(L+2)) := by
  induction n generalizing V with
  | zero =>
    have empty : V = ∅ := card_eq_zero.mp (by simpa using size)
    exact .done ∅ (by simp [common,empty])
  | succ n ih =>
    let A := V.filter fun x => 2*(nbr G V x).card ≤ V.card
    have av : A ⊆ V := filter_subset ..
    have half (f : Bool) (x : α) (le : 2*(nbr (color G f) V x).card ≤ V.card) :
        Locates G (nbr (color G f) V x) (n*(L+2)) := by
      rw [pow_succ 2 n] at size
      exact ih (by omega) ((card_le_card (nbr_sub ..)).trans_lt cap)
    apply Computes.ask (a:=1) (b:=L+(1+n*(L+2))) true (fun K => decide (Disjoint K A))
      (by simp) (by rw [Nat.succ_mul]; omega)
    intro flag
    cases flag with
    | false =>
      apply name true av ((card_le_card av).trans_lt cap) (fun _ _ hp => hp.1)
      · rintro K S ⟨_,bad⟩ dis
        exact (of_decide_eq_false bad dis).elim
      · exact fun x hx => half true x (mem_filter.mp hx).2
    | true =>
      apply name false (sdiff_subset (s:=V) (t:=A)) ((card_le_card sdiff_subset).trans_lt cap)
        (fun _ _ hp => hp.1)
      · rintro K S ⟨_,yes⟩ dis
        have out : Disjoint K A := of_decide_eq_true yes
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨both,xv⟩ := mem_inter.mp hx
        obtain ⟨xk,xs⟩ := mem_inter.mp both
        exact disjoint_left.mp dis xs (mem_sdiff.mpr ⟨xv,disjoint_left.mp out xk⟩)
      · intro x hx
        obtain ⟨xv,xl⟩ := mem_sdiff.mp hx
        have large : V.card < 2 * (nbr G V x).card :=
          lt_of_not_ge (fun h => xl (mem_filter.mpr ⟨xv,h⟩))
        have dis : Disjoint (nbr G V x) (nbr Gᶜ V x) := disjoint_left.mpr
          fun _ g h => other (mem_nbr.mp h).2 (mem_nbr.mp g).2
        have bound := card_le_card (union_subset (nbr_sub G V x) (nbr_sub Gᶜ V x))
        rw [card_union_of_disjoint dis] at bound
        exact half false x (show 2*(nbr Gᶜ V x).card ≤ V.card by omega)

theorem small (G : SimpleGraph α) (cap : V.card < 2^L) (h : digits L ≤ 27) :
    Locates G V (2^18*L*(digits L)^2) := by
  have ratio (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 27) : 2^j+2 ≤ 2^18*j^2 := by
    interval_cases j <;> decide
  have le : L+2 ≤ 2^18*(digits L)^2 :=
    (Nat.add_le_add_right (Schedule.digits_bound L).le 2).trans
      (ratio _ (Schedule.digits_ge_one L) h)
  exact (halve G cap cap).pad ((Nat.mul_le_mul_left _ le).trans_eq (by ring))

end Lemmata.PerfectComm.Paper.Halving
