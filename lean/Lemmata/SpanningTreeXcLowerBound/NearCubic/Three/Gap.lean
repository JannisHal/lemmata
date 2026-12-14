module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Degree

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Slack with zero, one and two omissions from the marked interior. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} [NeZero k] {p q : Pos k t} {J : Finset (Pos k t)}
def pairValue (q : Pos k t) := coeff q + coeff (parent q) - 1
def pairSum (k t : ℕ) [NeZero k] := ∑ q ∈ edges k t, pairValue q

lemma coeff_identity (p : Pos k t) :
    coeff p ^ 2 = (inc p).card * coeff p - coeff p + test (Tip p) := by
  by_cases ht : Tip p
  · obtain ⟨i,rfl⟩ := ht
    rw [show coeff (tip t i) = 1 from coeff_x _ _,inc_tip,card_singleton,yes (at_tip t i)]
    norm_num
  · unfold coeff
    rw [no ht]
    ring

lemma coeff_gap (k t : ℕ) [NeZero k] :
    (∑ p : Pos k t, coeff p ^ 2) = pairSum k t + 1 := by
  have h := inc_sum (k := k) (t := t) (fun p _ => coeff p)
  simp only [sum_const,nsmul_eq_mul] at h
  simp only [coeff_identity,sum_add_distrib,sum_sub_distrib,coeff_sum,sum_tip,pairSum,pairValue,
    sum_const,nsmul_eq_mul,card_edges_real] at h ⊢
  linarith

def lost (q : Pos k t) (J : Finset (Pos k t)) := q ∈ J ∨ parent q ∈ J
def omitted (J : Finset (Pos k t)) :=
  (∑ q ∈ edges k t, test (lost q J)) + (∑ i, test (tip t i ∈ J)) - (J.card:ℝ)

omit [NeZero k] in
lemma lost_one (q p : Pos k t) : lost q {p} ↔ p ∈ ends q := by simp [lost,ends,eq_comm]

lemma tip_sum (p : Pos k t) : (∑ i, test (tip t i ∈ ({p} : Finset (Pos k t)))) = test (Tip p) := by
  rcases p with i | ⟨i,h⟩
  · simp [test,Tip,tip,x]
  · by_cases he : h = 0 <;> simp [test,Tip,tip,x,he]
    exact Ne.symm he

lemma omitted_one (p : Pos k t) : omitted {p} = coeff p := by
  rw [omitted,tip_sum,card_singleton,Nat.cast_one]
  simp_rw [lost_one]
  rw [test_count]
  rfl

lemma lost_two (hq : q ∈ edges k t) (hp : p ∈ edges k t) :
    test (lost p (ends q)) =
    test (lost p {q}) + test (lost p {parent q}) - test (p = q) := by
  have hh : p = q ↔ lost p {q} ∧ lost p {parent q} := by
    rw [lost_one,lost_one]
    constructor
    · rintro rfl
      simp [ends]
    · rintro ⟨h₁,h₂⟩
      exact (ends_inj hq hp (insert_subset h₁ (singleton_subset_iff.mpr h₂))).symm
  have he : lost p (ends q) ↔ lost p {q} ∨ lost p {parent q} := by
    simp [lost,ends,or_assoc,or_left_comm,or_comm]
  rw [he,hh]
  by_cases h : lost p {q} <;> by_cases h' : lost p {parent q} <;> norm_num [test,h,h']

lemma tip_two (hq : q ∈ edges k t) (i : Fin k) :
    test (tip t i ∈ ends q) = test (tip t i ∈ ({q} : Finset (Pos k t))) +
      test (tip t i ∈ ({parent q} : Finset (Pos k t))) := by
  by_cases h : tip t i = q
  · simp [ends,h,test,distinct hq]
  · simp [ends,h,test]

lemma omitted_pair (hq : q ∈ edges k t) : omitted (ends q) = pairValue q := by
  rw [pairValue,← omitted_one,← omitted_one]
  have hh := sum_congr rfl fun p hp => lost_two hq hp
  have he : (∑ p ∈ edges k t, test (p = q)) = 1 := by
    rw [sum_eq_single_of_mem q hq (fun _ _ hn => no hn),yes rfl]
  simp only [omitted,hh,tip_two hq,sum_sub_distrib,sum_add_distrib,he,ends_card hq,
    card_singleton,Nat.cast_ofNat,Nat.cast_one]
  ring

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
