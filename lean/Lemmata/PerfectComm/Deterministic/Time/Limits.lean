module

public import Lemmata.PerfectComm.Deterministic.Time.Clocks

@[expose] public section

/-! Scale comparisons. The most expensive search is enumeration of the
class of tests. Even the intermediate subsets of candidate input/output
pairs, before checking that each defines a function, fit the budget. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

open Lemmata.PerfectComm Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable [∀ i, Fintype (α i)] {G : ∀ i, SimpleGraph (α i)}
  {U V X Y Z D : ∀ i, Finset (α i)} {L : ∀ i, Finset (Finset (α i))}
  {v₁ v₂ v₃ : ∀ i, α i} {μ ν : ∀ i, α i → ℝ} {r z : I → ℝ} {e : I → Bool}

theorem length_le (n : ℕ) : digits n ≤ rowscale n :=
  Nat.le_mul_of_pos_right _ (pow_pos (digits_pos _) 2)

theorem power_bound (n H : ℕ) :
    (H*(depth (digits n)+1))*2^depth (digits n) ≤ (H*4)*rowscale n := by
  rw [Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left H (limits (digits_pos n)).2.1)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (length_le _))

theorem query_size {n H m : ℕ} (hm : m ≤ 2*H*digits (digits n)) :
    (n+1)^(4*m+12) ≤ 2^((8*H+12)*rowscale n) := by
  apply (Nat.pow_le_pow_left (show n+1 ≤ 2^digits n from below n) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  let J := digits (digits n)
  have p : 0 < J := digits_pos _
  have j : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ p
  have b : 4*m+12 ≤ (8*H+12)*J := by
    change m ≤ 2*H*J at hm
    nlinarith only [p,hm]
  exact (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ j))).trans_eq
    (by unfold rowscale J; ring)

theorem code_size {n H m : ℕ} (hm : m ≤ 2*H*digits (digits n)) :
    (m*(n+1)^(4*m+12)+1)^m ≤ 2^((10*H+12)*(2*H)*rowscale n) := by
  let L := digits n
  let J := digits L
  have lp : 0 < L := digits_pos _
  have jp : 0 < J := digits_pos _
  have p := Nat.one_le_pow (4*m+12) (n+1) (Nat.succ_pos _)
  have left : m*(n+1)^(4*m+12)+1 ≤ (m+1)*(n+1)^(4*m+12) := by
    rw [add_mul,one_mul]; omega
  have up : m*(n+1)^(4*m+12)+1 ≤ 2^(m+L*(4*m+12)) := by
    rw [pow_add (2:ℕ) m,pow_mul (2:ℕ) L]
    exact left.trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=m))
      (Nat.pow_le_pow_left (show n+1 ≤ 2^L from below n) _))
  apply (Nat.pow_le_pow_left up _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have step : m+L*(4*m+12) ≤ L*(5*m+12) := by
    have := Nat.le_mul_of_pos_left m lp
    nlinarith only [this]
  have b : 5*m+12 ≤ (10*H+12)*J := by
    change m ≤ 2*H*J at hm
    nlinarith only [jp,hm]
  exact (Nat.mul_le_mul (step.trans (Nat.mul_le_mul_left _ b)) hm).trans_eq
    (by unfold rowscale J L; ring)

theorem clock_of_scale (v : Known s (fun i => (univ : Finset (α i))))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i))) (H : ℕ) (pos : 1 ≤ H) :
    Clock s α (fun i => H*(depth (digits (Fintype.card (α i)))+1))
      (fun i => depth (digits (Fintype.card (α i)))) := by
  let n := fun i => Fintype.card (α i)
  let L := fun i => digits (n i)
  let d := fun i => depth (L i)
  let m := fun i => H*(d i+1)
  have hl : Known s L := v.fcard.digits
  have tl : Small s L := (Small.scale _).mono (fun i => (length_le _).trans_eq (eq i).symm)
  have kd : Known s d := hl.depth tl
  have td : Small s d := (tl.add (Small.const _ 1)).mono
    (fun i => (depth_le (L i)).trans (Nat.add_le_add_right (Nat.log_le_self _ _) _))
  have km : Known s m := (Known.nat s H).nmul (kd.nadd (Known.nat _ 1))
  have tm : Small s m := (Small.const s H).mul (td.add (Small.const _ 1))
  have cmp (i : I) : m i ≤ 2*H*digits (digits (n i)) :=
    (Nat.mul_le_mul_left _ (limits (digits_pos (n i))).2.2).trans_eq (by ring)
  have b : ChoiceBound s α (fun i => 4*m i+12) := by
    refine ⟨8*H+12,fun i => ?_⟩
    rw [budget,eq]
    exact query_size (cmp i)
  have many : Small s (fun i => (m i * (n i+1)^(4*m i+12)+1)^m i) := by
    refine ⟨(10*H+12)*(2*H),fun i => ?_⟩
    rw [budget,eq]
    exact code_size (cmp i)
  refine ⟨km,kd,tm,td,fun _ => pos.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    ?_,b,AllCodes.of_bound v km tm b many⟩
  apply Small.big _ (H*4)
  intro i
  rw [eq]
  exact power_bound ..

end Lemmata.PerfectComm.StabGen.Time
