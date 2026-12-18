module

public import Lemmata.PerfectComm.Paper.Sweep
public import Lemmata.PerfectComm.Weighted.Bound

@[expose] public section

/-! The three-exclusion corollary by the nonrecursive protocol of
Appendix C. We keep the cost of the old stage and both name lists. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Old
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {U V Y N : Finset α}
  {l : Logbook α} {h L n j : ℕ} {f : Bool}

/-- Reciprocal of the frequency parameter α = 2h/m. -/
def ratio : ℕ := 2^170
def roundCost (h L : ℕ) := cost h (length h) + (nameCost ratio L + nameCost ratio L)

lemma rare (stage : StabGen.Stage G counting V (length h) 4 (24*h) (2^13*h) U l) :
    (U.filter fun x => freq l x < 4*h).card * 2^(8*h) ≤ V.card := by
  have sm := stage.total
  rw [show 24*h = 4*(2*(2*h))+8*h by omega] at sm
  have out := damp_rare counting_nn sm
  rw [mass_counting,mass_counting,show 2*(2*h) = 4*h by omega,le_div_iff₀ (by positivity)] at out
  exact_mod_cast out

lemma few (ph : 1 ≤ h) (stage : StabGen.Stage G counting V (length h) 4 (24*h) (2^13*h) U l)
    (names : N.card ≤ 2*ratio) (Y : Finset α) (f : Bool) :
    (neighbors G f l (length h) ratio Y N).card * 2^(h+2) ≤ V.card := by
  have log := stage.log
  rw [mass_counting] at log
  have pm : 0 < length h := by unfold length; positivity
  have cap := neighbor_bound log (stage.len f) pm names Y
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^512)
  rw [mul_assoc,← pow_add]
  apply (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h+2+512 ≤ 2^13*h))).trans
  exact cap.trans_eq (by
    rw [mul_comm V.card,ratio,← pow_mul,show 4 = (2:ℕ)^2 by decide,← pow_add])

variable [Fintype α]

private lemma tests (ph : 1 ≤ h) (cap : V.card < 2^L)
    (uv : U ⊆ V) (stage : StabGen.Stage G counting V (length h) 4 (24*h) (2^13*h) U l)
    (next : ∀ X : Finset α, X ⊆ V → X.card*2^h ≤ V.card → Tests G X n) :
    Tests G U (nameCost ratio L + (nameCost ratio L + n)) := by
  let D := U.filter fun x => freq l x < 4*h
  let A := U.filter fun x => 4*h ≤ freq l x ∧ 2*h ≤ hits true x l
  let B := (U.filter fun x => 4*h ≤ freq l x) \ A
  have av : A ⊆ V := (filter_subset ..).trans uv
  have bv : B ⊆ V := sdiff_subset.trans ((filter_subset ..).trans uv)
  have dv : D ⊆ V := (filter_subset ..).trans uv
  have eq : U = A ∪ (B ∪ D) := by
    ext x
    by_cases small : freq l x < 4*h
    · simp [A,B,D,small,not_le.mpr small]
    · by_cases high : 2*h ≤ hits true x l <;> simp [A,B,D,small,le_of_not_gt small,high]
  have many {x : α} {f : Bool} (k : 2*h ≤ hits f x l) : length h ≤ ratio*hits f x l := by
    unfold length ratio
    omega
  have am (x) (hx : x ∈ A) := many (mem_filter.mp hx).2.2
  have bm (x) (hx : x ∈ B) : length h ≤ ratio*hits false x l := by
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hx
    obtain ⟨xu,hx⟩ := mem_filter.mp hb
    have low : ¬2*h ≤ hits true x l := fun e => ha (mem_filter.mpr ⟨xu,hx,e⟩)
    unfold freq at hx
    exact many (by omega)
  have pm : 0 < length h := by unfold length; positivity
  rw [eq]
  apply pass true (B ∪ D) pm (stage.len true) ((card_le_card av).trans_lt cap) am
  intro I _ si
  let P := neighbors G true l (length h) ratio A I
  have pv : P ⊆ V := (neighbor_sub ..).trans av
  rw [union_left_comm]
  apply pass false (P ∪ D) pm (stage.len false) ((card_le_card bv).trans_lt cap) bm
  intro J _ sj
  let Q := neighbors G false l (length h) ratio B J
  have qv : Q ⊆ V := (neighbor_sub ..).trans bv
  apply next _ (union_subset qv (union_subset pv dv))
  have p : P.card * 2^(h+2) ≤ V.card := few ph stage si _ _
  have q : Q.card * 2^(h+2) ≤ V.card := few ph stage sj _ _
  have d : D.card * 2^(h+2) ≤ V.card :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : h+2 ≤ 8*h))).trans
      (rare stage)
  have le : (Q ∪ (P ∪ D)).card ≤ Q.card + (P.card + D.card) :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)
  apply (Nat.mul_le_mul_right _ le).trans
  rw [pow_add,← mul_assoc] at p q d
  rw [add_mul,add_mul]
  omega

lemma round (free : Free G) (ph : 1 ≤ h) (cap : V.card < 2^L)
    (next : ∀ X : Finset α, X ⊆ V → X.card*2^h ≤ V.card → Tests G X n) :
    Tests G V (roundCost h L + n) := by
  by_cases pw : 0 < Weighted.mass counting V
  · rw [roundCost,add_assoc,add_assoc]
    apply (plan free counting_nn pw ph).compute flag
    intro U uv ρ ok
    have stage := ok.active
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero ok.size),sdiff_empty] at stage
    exact tests ph cap uv stage next
  · have eq : V = ∅ := by
      rw [mass_counting] at pw
      exact card_eq_zero.mp (by simpa using pw)
    exact .done ∅ (by simp [common,eq,flag])

theorem play (free : Free G) (ph : 1 ≤ h) (cap : V.card < 2^L)
    (size : V.card < 2^(h*j)) : Tests G V (j*roundCost h L) := by
  induction j generalizing V with
  | zero =>
    have eq : V = ∅ := card_eq_zero.mp (by simpa using size)
    exact .done ∅ (by simp [common,eq,flag])
  | succ j ih =>
    rw [Nat.succ_mul,add_comm]
    apply round free ph cap
    intro X xv gain
    apply ih ((card_le_card xv).trans_lt cap)
    rw [Nat.mul_succ,pow_add] at size
    exact Nat.lt_of_mul_lt_mul_right (gain.trans_lt size)

lemma total (ph : 1 ≤ h) :
    h * roundCost h (h*h) ≤ 2^189 * h^3 := by
  unfold roundCost nameCost ratio cost bits length
  have le : 1 ≤ h^2 := Nat.one_le_pow _ _ ph
  nlinarith only [Nat.mul_le_mul_left h le,show 0 ≤ h^3 by omega]

/-- Corollary weighted. Here scale n = floor(sqrt(floor(log₂ n))) + 1,
which equals the ceiling square root of the binary length. -/
theorem weighted (free : Free G) : Can (game G) (2^189 * (scale (Fintype.card α))^3) := by
  let h := scale (Fintype.card α)
  have ph : 1 ≤ h := Nat.succ_pos _
  have cap : (univ : Finset α).card < 2^(h*h) := by rw [card_univ]; exact order_bound _
  exact (play free ph cap cap).can.pad (total ph)

end Lemmata.PerfectComm.Paper.Old
