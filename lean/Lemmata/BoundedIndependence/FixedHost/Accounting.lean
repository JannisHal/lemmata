module

public import Lemmata.BoundedIndependence.FixedHost.Row
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Accounting for the 185n-city transfer, given the finite incidence data
    of a tour. Charges, their evenness and the decoded assignment are derived. -/
namespace FixedHost
open Finset
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]

def Host.block (A : Host V J) (v : V) := univ.filter (fun j => A.owner j = v)
def Host.occ (A : Host V J) (v : V) := univ.filter (fun j => v ∈ A.vars j)

structure Ledger (A : Host V J) (b : J → Bool) (r : ℕ) where
  s : J → V → Switch
  row : J → RowFrame
  law : ∀ j, Realizes (A.vars j) (b j) (s j) (row j)
  ord : V → List J
  unique : ∀ v, (ord v).Nodup
  complete : ∀ v, (ord v).toFinset = A.occ v
  start : V → ℕ
  finish : V → ℕ
  aligned : ∀ v, Route (fun j => s j v) (start v) (ord v) (finish v)
  missing : V → ℕ
  inner : V → ℕ
  links : ∀ v, (∑ j ∈ A.block v, ((row j).outU + (row j).outV)) + missing v =
    2 + start v + finish v + 2 * inner v
  budget : (∑ j, ((row j).deficit + ∑ v ∈ A.vars j, (s j v).deficit)) +
    (∑ v, missing v) ≤ 2*r

namespace Ledger
variable {A : Host V J} {b : J → Bool} {r : ℕ} (T : Ledger A b r)

def changes (v : V) := ∑ j ∈ A.occ v, (T.s j v).change
def rowCost (j : J) := rowCharge (A.vars j) (T.s j) (T.row j)
def charge (v : V) := T.changes v + (∑ j ∈ A.block v, T.rowCost j) + T.missing v
def bad (T : Ledger A b r) : Finset V := univ.filter (fun v => T.charge v ≠ 0)
def bit (v : V) : Bool := decide (T.start v = 0)

lemma order_eq (v : V) :
    T.changes v = ((T.ord v).map fun j => (T.s j v).change).sum := by
  unfold changes
  rw [← T.complete v, List.sum_toFinset _ (T.unique v)]

theorem charge_even (v : V) : T.charge v % 2 = 0 := by
  have hp := sum_parity (s := A.block v) (f := T.rowCost)
    (g := fun j => (T.row j).outU + (T.row j).outV) (fun j _ => (T.law j).parity)
  have hc : T.changes v % 2 = (T.start v + T.finish v) % 2 := by
    rw [T.order_eq]
    exact (T.aligned v).parity
  have := T.links v
  unfold charge
  omega

lemma sum_changes :
    (∑ v, T.changes v) = ∑ j, ∑ v ∈ A.vars j, (T.s j v).change := by
  unfold changes Host.occ
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← sum_filter]
  simp

lemma charge_budget : (∑ v, T.charge v) ≤ 2*r := by
  have hb : (∑ v, ∑ j ∈ A.block v, T.rowCost j) = ∑ j, T.rowCost j :=
    sum_fiberwise univ A.owner T.rowCost
  unfold charge
  rw [sum_add_distrib, sum_add_distrib, hb, T.sum_changes, ← sum_add_distrib]
  refine le_trans (Nat.add_le_add_right (sum_le_sum ?_) _) T.budget
  intro j _
  unfold rowCost rowCharge
  rw [← add_assoc, add_comm _ (T.row j).deficit, add_assoc, ← sum_add_distrib]
  apply Nat.add_le_add_left
  refine sum_le_sum ?_
  intro v _
  have := (T.s j v).change_le
  omega

theorem bad_card : T.bad.card ≤ r := by
  have h : (∑ v : V, if T.charge v ≠ 0 then (2:ℕ) else 0) ≤ 2*r := by
    refine le_trans (sum_le_sum ?_) T.charge_budget
    intro v _
    have := T.charge_even v
    split <;> omega
  rw [← sum_filter, sum_const_nat (m := 2) (fun _ _ => rfl)] at h
  unfold bad
  omega

lemma bit_ok (j : J) (v : V) (hv : v ∈ A.vars j) (h : T.charge v = 0) :
    (T.s j v).change = 0 ∧ T.bit v = decide ((T.s j v).p = 0) := by
  have hc : T.changes v = 0 := by unfold charge at h; omega
  have hj : j ∈ A.occ v := by simp [Host.occ, hv]
  refine ⟨sum_eq_zero_iff.mp hc j hj, ?_⟩
  have hm : j ∈ T.ord v := by rw [← List.mem_toFinset, T.complete]; exact hj
  rw [T.order_eq] at hc
  have he := (T.aligned v).same hc j hm
  simp [bit, he]

lemma correct_closed (j : J) (hj : Disjoint (A.vars j) T.bad) :
    A.parity T.bit j = (b j).toNat := by
  have hz : ∀ v ∈ A.vars j, T.charge v = 0 := by
    intro v hv
    have := disjoint_left.mp hj hv
    simpa [bad] using this
  have hown := hz _ (A.incident j)
  have hsum : (∑ k ∈ A.block (A.owner j), T.rowCost k) = 0 := by
    unfold charge at hown
    omega
  have hm : j ∈ A.block (A.owner j) := by simp [Host.block]
  have hrow := sum_eq_zero_iff.mp hsum j hm
  exact (T.law j).correct T.bit hrow (fun v hv => T.bit_ok j v hv (hz v hv))

/-- The factor 3 follows from counting expensive edge ends and degree seven. -/
theorem decode (T : Ledger A b r) : ∃ y, A.loss b y ≤ 3*r := by
  have hc : A.closedLoss b T.bad T.bit = 0 := by
    refine sum_eq_zero ?_
    intro j _
    by_cases hj : Disjoint (A.vars j) T.bad
    · simp [hj, Host.wrong, T.correct_closed j hj]
    · simp [hj]
  obtain ⟨y,hy⟩ := A.round b T.bad T.bit
  have := T.bad_card
  exact ⟨y, by omega⟩

end Ledger
end FixedHost
