module

public import Lemmata.PerfectComm.Deterministic.Finish

@[expose] public section

/-! The tree is constructed from n and the adjacency table alone.
A single pair of fixed constants (d₀,H) works at every order. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (digits Perfect)
open Base (Deep Wide)

def rowscale (n : ℕ) := digits n * (digits (digits n))^2

def bitConst (H : ℕ) := 16*(18003*H^3)

def fits (L d : ℕ) := L ≤ (d+1)*2^d

theorem fits_max (L : ℕ) : fits L (digits L) := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [digits]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le

/-- Least suitable depth, found in at most digits L + 1 tests. -/
def depth (L : ℕ) := Nat.find (show ∃ r, fits L r from ⟨_,fits_max L⟩)

theorem limits {L : ℕ} (pl : 0 < L) :
    let d := depth L
    L ≤ (d+1)*2^d ∧ (d+1)*2^d ≤ 4*L ∧ d+1 ≤ 2*digits L := by
  let d := depth L
  have good : fits L d := Nat.find_spec (show ∃ r, fits L r from ⟨_,fits_max L⟩)
  have low : L ≤ (d+1)*2^d := good
  have cap : d ≤ digits L := Nat.find_min' _ (fits_max L)
  have pos : 0 < digits L := by unfold digits; omega
  refine ⟨low,?_,by change d+1 ≤ _; omega⟩
  change (d+1)*2^d ≤ 4*L
  by_cases z : d = 0
  · rw [z,pow_zero]; omega
  · have prior : ¬ fits L (d-1) := Nat.find_min (show ∃ r, fits L r from ⟨_,fits_max L⟩)
      (show d-1 < d by omega)
    have prev := show d*2^(d-1) < L by simpa [fits,Nat.sub_add_cancel (by omega : 1 ≤ d)] using prior
    have fac := Nat.mul_le_mul_right (2^(d-1)) (show d+1 ≤ 2*d by omega)
    have eq : (2:ℕ)^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [eq]
    linarith only [fac,prev]

theorem depth_le (L : ℕ) : depth L ≤ digits L := Nat.find_min' _ (fits_max L)

theorem below (n : ℕ) : n < 2^digits n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
theorem digits_pos (n : ℕ) : 0 < digits n := Nat.succ_pos _

theorem bigOrder {n m d : ℕ} (size : d+1 ≤ m) (low : digits n ≤ (d+1)*2^d) :
    n < 2^(2^(2*m)) := by
  apply (below n).trans_le
  apply Nat.pow_le_pow_right (by decide)
  apply low.trans
  have small := Nat.mul_le_mul_right (2^d) (Nat.lt_two_pow_self (n:=d+1)).le
  rw [← pow_add] at small
  exact small.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem bit_cap {n m d H : ℕ} (eq : m = H*(d+1)) (size : d+1 ≤ m)
    (low : digits n ≤ (d+1)*2^d) (high : (d+1)*2^d ≤ 4*digits n)
    (steps : d+1 ≤ 2*digits (digits n)) :
    Build.cost m d + (m*digits n+2*m*digits n) ≤ bitConst H * rowscale n := by
  have ep : 0 < m := by omega
  have small := Build.cost_bound m d (by omega) ep
  have endCap : m*digits n + 2*m*digits n ≤ 3*m^3*2^d := by
    have ord := low.trans (Nat.mul_le_mul_right _ (size.trans (by nlinarith : m ≤ m^2)))
    have use := Nat.mul_le_mul_left (3*m) ord
    linarith only [use]
  apply (Nat.add_le_add small endCap).trans
  apply le_trans _ ((Lemmata.PerfectComm.Multi.cost (18003*H^3) high steps).trans_eq
    (by unfold bitConst rowscale; ring))
  rw [eq]
  exact le_of_eq (by ring)

variable {α : Type} [Fintype α] [Labels α] [Nonempty α]
  {G : SimpleGraph α} {H d₀ : ℕ}

def generate (d₀ H : ℕ) (G : SimpleGraph α) : Tree α Unit :=
  let d := depth (digits (Fintype.card α))
  let m := H * (d+1)
  (Build.make G d₀ m d univ Finish.white).bind (Finish.finish G m)

theorem generate_checked (deep : Deep d₀) (wide : Wide d₀ H) (pg : Perfect G) :
    Checked G univ (bitConst H * rowscale (Fintype.card α))
      (generate d₀ H G) (Finish.End G) := by
  let n := Fintype.card α
  let L := digits n
  let d := depth L
  let m := H*(d+1)
  have le : 16*(d+1) ≤ m := Nat.mul_le_mul_right _ wide.1
  have size : d+1 ≤ m := by omega
  obtain ⟨low,high,steps⟩ := limits (digits_pos n)
  change L ≤ (d+1)*2^d at low
  change (d+1)*2^d ≤ 4*L at high
  have plan := Build.run (m:=m) pg deep wide (Nat.succ_pos d) rfl
    (bigOrder size low) (i:=d) (r:=1) rfl
  have first := plan univ Finish.white Finish.white_nn
  apply first.thenDo (n:=m*L+2*m*L) (bit_cap rfl size low high steps)
  intro U sub l log
  have cap : (univ : Finset α).card < 2^L := by rw [card_univ]; exact below n
  have sparse : L ≤ 256*(m*2^d) := by
    rw [← mul_assoc]
    exact low.trans (Nat.mul_le_mul_right _ (by omega))
  exact Finish.end_ok log cap (digits_pos n) (by omega) sub
    (low.trans (Nat.mul_le_mul_right _ (by omega))) sparse

theorem constants : ∃ H, Deep 12 ∧ Wide 12 H :=
  (Base.wide_exists 12).imp (fun _ hw => ⟨by norm_num [Deep],hw⟩)

end Lemmata.PerfectComm.StabGen
